#!/usr/bin/env python3
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0
"""Regenerate every program's generated Lean files from a C++ build, or check them.

Runs each program's bench executable (BUILD/bench/<target> export) into a scratch directory, with
one run id and the commit placeholder, and compares the results byte for byte with
formal/GordieHoweCerts/Generated/<program>/ and formal/Check/{Native,Kernel}/GordieHoweCheck/<program>
(.lean and directory). Nothing is masked: a file whose provenance differs is a difference. Without
--check the tree is updated, files an export no longer writes are removed, and the result is compared
again. With --check nothing is written and any difference fails. No file is written unless every
export succeeded. Raw .cert files are not checked in. A module the exports stopped writing (the
tableau modules, which the parameters replace) is removed with the others.

The test data of the Lean tests (formal/Test/GordieHoweTest/Data/<Program>/, TEST_DATA below) is
regenerated or checked with the rest: the exports of the compiler's own small programs
(BUILD/gordiehowe/tests/gordiehowe_int_equal_test's export cases), of which the tests keep the
program, its parameters, its data and its certificates, as modules of the test library
(the module prefix GordieHoweCerts.Generated.<Program>.QROMParams becomes
GordieHoweTest.Data.<Program>; the namespaces stay). They record that test's own commit and run
markers.

A program with figure choices (its export's Choices module) has its Figures module written by the
Lean printer (formal/scripts/print_figures.sh ROOT OUT, which builds the four modules it reads:
Program, Params, FieldTable, Choices), not by the export. Without --print-figures that module is
left as it is: neither compared nor removed. With --print-figures the printer runs once per such
program, from formal/: into the tree, or with --check into the scratch directory, compared with the
tree's. PRINTER (--printer) is the command, for example under the Lean build lock.

With --v2 DIR every V2 export root is also written, below DIR (scripts/export_application.py's
table: one directory per V2 profile, each application's export test in order), and checked there.
The V2 roots are not checked in: DIR is outside formal/, and they record the commit of the build's
C++ source (export_application.source_commit) in place of the placeholder.

Build the executables first (EXPORT_TARGETS below; formal/README.md). The list of programs is the
checked-in set: an exported program outside it is ignored, a listed program with no export fails, and
a checked-in file of no listed program fails.
"""

import argparse
from concurrent.futures import ThreadPoolExecutor
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile

import export_application

COMMIT = "EXPORTER_COMMIT"
RUN_ID = "exports"
GENERATED = "GordieHoweCerts/Generated/"
CHECKS = ("Check/Native/GordieHoweCheck/", "Check/Kernel/GordieHoweCheck/")
PRINTER = "scripts/print_figures.sh"

CONSTRUCTIONS = ("Falcon512/Emulated", "Falcon512/Native", "Falcon512/Ring/Carrier",
                 "Falcon512/Ring/Native", "MLDSA44/Emulated", "MLDSA44/Native",
                 "MLDSA44/Ring/Carrier", "MLDSA44/Ring/Native", "MDL/MLDSA44/Attrs1",
                 "SHA256/Batched8Blocks", "SHA256/Batched8KiB", "SHA3/Batched1KiB")
ROM_ONLY = ("MDL/ECDSA", "RSA2048/Goldilocks2/Msg2KiB", "SHA256/Batched1KiB", "SHA256/Batched2KiB",
            "SHA256/Batched32KiB", "SHA256/Batched64B", "SHA3/Batched32KiB", "SHA3/Batched8KiB")
PROGRAMS = frozenset(
    [f"{p}/{params}" for p in CONSTRUCTIONS for params in ("ROMParams", "QROMParams")]
    + [f"{p}/ROMParams" for p in ROM_ONLY] + ["SignedV2Seed41"])

RSA_CONFIG = "auto:9:2048:batched:2:narrow"


def cases():
    """Each export: (profile, bench target, its options). narrow writes ROMParams, wide QROMParams."""
    result = []
    for profile in ("narrow", "wide"):
        for target in ("falcon_emulated_bench", "falcon_native_bench", "mldsa_native_bench",
                       "mldsa_emulated_bench", "sha256_compare_bench"):
            result.append((profile, target, ()))
        for target in ("falcon_ring_bench", "mldsa_ring_bench"):
            result.append((profile, target, ("--ring-size", "64")))
        result.append((profile, "pq_mdoc_bench", ("--attrs", "1")))
    result.append(("narrow", "mdoc_bench", ()))
    result.append(("narrow", "rsa_pkcs1_bench", ("--configs", RSA_CONFIG)))
    result.append(("v2", "aggregation_signed_bench", ()))
    for profile, sizes in (("narrow", (64, 1024, 2048, 8192, 32768)), ("wide", (8192,))):
        result += [(profile, "sha256_compare_bench", ("--mode", "batched", "--bytes", str(size)))
                   for size in sizes]
    for profile, sizes in (("narrow", (1024, 8192, 32768)), ("wide", (1024,))):
        result += [(profile, "keccak_compare_bench", ("--bytes", str(size))) for size in sizes]
    return result


EXPORT_TARGETS = tuple(sorted({case[1] for case in cases()}))


def owner(rel, programs):
    """The program a path below formal/ belongs to, or None."""
    for root in (GENERATED, *CHECKS):
        if rel.startswith(root):
            stem = rel[len(root):]
            if root != GENERATED and stem.endswith(".lean"):
                stem_program = stem[:-len(".lean")]
                if stem_program in programs:
                    return stem_program
            parts = stem.split("/")
            for i in range(len(parts) - 1, 0, -1):
                candidate = "/".join(parts[:i])
                if candidate in programs:
                    return candidate
            return None
    return None


def provenance_errors(rel, data):
    """Where an exported Lean file states provenance other than the fixed commit and run id."""
    errors = []
    for line in re.findall(rb"(?m)^- C\+\+ commit: `([^`]*)`$", data):
        if line != COMMIT.encode():
            errors.append(f"{rel}: C++ commit {line.decode()}")
    for line in re.findall(rb"(?m)^- bench run: `([^`]*)`$", data):
        if line != RUN_ID.encode():
            errors.append(f"{rel}: bench run {line.decode()}")
    for line in re.findall(rb'(?m)^\s*cppCommit := "([^"]*)"', data):
        if line != COMMIT.encode():
            errors.append(f"{rel}: cppCommit {line.decode()}")
    for line in re.findall(rb'(?m)^\s*runId := "([^"]*)"', data):
        if line != RUN_ID.encode():
            errors.append(f"{rel}: runId {line.decode()}")
    return errors


def run_export(build, scratch, index, case, timeout):
    """One export into its own scratch directory; raises on failure."""
    profile, target, options = case
    directory = scratch / f"{index:02d}-{profile}-{target}"
    directory.mkdir(parents=True)
    env = {k: v for k, v in os.environ.items() if not k.startswith(("GH_", "PQ_"))}
    env["GH_THREADS"] = "single"
    command = [str(build / "bench" / target), "export", "--profile", profile, "--dir",
               str(directory), "--commit", COMMIT, "--run-id", RUN_ID, *options]
    result = subprocess.run(command, cwd=directory, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=timeout, check=False)
    if result.returncode:
        tail = result.stdout.decode(errors="replace")[-2000:]
        raise RuntimeError(f"export failed ({result.returncode}): {' '.join(command)}\n{tail}")
    print(f"exported {profile} {target} {' '.join(options)}", flush=True)
    return directory


def collect(directories, programs):
    """The exported files of the listed programs, as {path below formal/: source file}."""
    found = {}
    ignored = 0
    for directory in directories:
        for path in sorted(p for p in directory.rglob("*") if p.is_file()):
            rel = path.relative_to(directory).as_posix()
            if path.suffix == ".cert":
                continue
            if path.suffix not in (".lean", ".ghc"):
                raise RuntimeError(f"unexpected export file: {rel}")
            if owner(rel, programs) is None:
                ignored += 1
                continue
            if rel in found and found[rel].read_bytes() != path.read_bytes():
                raise RuntimeError(f"two exports disagree: {rel}")
            found[rel] = path
    return found, ignored


def tracked_files(formal):
    """Every file under the generated and check trees, as paths below formal/."""
    result = []
    for root in (GENERATED, *CHECKS):
        base = formal / root
        if base.is_dir():
            result += [p.relative_to(formal).as_posix() for p in base.rglob("*") if p.is_file()]
    return sorted(result)


def printed_roots(found):
    """The generated directories (paths below formal/) whose export has figure choices."""
    suffix = "/Choices.lean"
    return sorted(rel[:-len(suffix)] for rel in found
                  if rel.startswith(GENERATED) and rel.endswith(suffix))


def printer_owned(rel, found):
    """Whether REL is a Figures module the Lean printer writes (its Choices module is exported)."""
    return rel.endswith("/Figures.lean") and rel[:-len("/Figures.lean")] in printed_roots(found)


def compare(formal, found, programs):
    """Files to write, files to remove, and files of no listed program."""
    write = [rel for rel, source in sorted(found.items())
             if not (formal / rel).is_file()
             or (formal / rel).read_bytes() != source.read_bytes()]
    current = tracked_files(formal)
    remove = [rel for rel in current if rel not in found and not printer_owned(rel, found)
              and owner(rel, programs) is not None]
    unowned = [rel for rel in current if owner(rel, programs) is None]
    return write, remove, unowned


def print_figures(formal, found, out, printer, timeout):
    """Runs the Lean printer (PRINTER ROOT OUT, from formal/) for each program with figure
    choices, writing its Figures module below OUT (formal/ or a scratch directory). Returns the
    paths below OUT it wrote."""
    written = []
    for base in printed_roots(found):
        module = base.replace("/", ".")
        rel = base + "/Figures.lean"
        target = out / rel
        target.parent.mkdir(parents=True, exist_ok=True)
        command = [*printer, module, str(target)]
        result = subprocess.run(command, cwd=formal, stdout=subprocess.PIPE,
                                stderr=subprocess.STDOUT, timeout=timeout, check=False)
        if result.returncode:
            tail = result.stdout.decode(errors="replace")[-2000:]
            raise RuntimeError(f"the figures of {module}: {' '.join(command)} failed "
                               f"({result.returncode}):\n{tail}")
        if not target.is_file():
            raise RuntimeError(f"the printer wrote no {rel}")
        written.append(rel)
    return written


def regenerate(build, formal, *, case_list=None, programs=PROGRAMS, check=False, jobs=4,
               timeout=1800, scratch_parent=None, figures=False, printer=(PRINTER,)):
    """Returns 0 when the tree matches the exports at the end, otherwise 1."""
    case_list = cases() if case_list is None else case_list
    missing = sorted({c[1] for c in case_list if not (build / "bench" / c[1]).is_file()})
    if missing:
        raise RuntimeError(f"build these targets first: {' '.join(missing)}")
    with tempfile.TemporaryDirectory(prefix="regenerate-exports-", dir=scratch_parent) as folder:
        scratch = Path(folder)
        with ThreadPoolExecutor(jobs) as pool:
            directories = list(pool.map(
                lambda item: run_export(build, scratch, item[0], item[1], timeout),
                enumerate(case_list)))
        found, ignored = collect(directories, programs)
        absent = sorted(programs - {owner(rel, programs) for rel in found})
        if absent:
            raise RuntimeError(f"no export of: {' '.join(absent)}")
        errors = [e for rel, source in found.items() if rel.endswith(".lean")
                  for e in provenance_errors(rel, source.read_bytes())]
        if errors:
            raise RuntimeError("wrong provenance:\n" + "\n".join(errors))
        write, remove, unowned = compare(formal, found, programs)
        if unowned:
            print("FAIL: files of no listed program:\n  " + "\n  ".join(unowned))
            return 1
        print(f"{len(found)} files of {len(programs)} programs; {ignored} other exported files "
              f"ignored; differ or new: {len(write)}; no longer exported: {len(remove)}")
        if check:
            for rel in write:
                print("  differs:", rel)
            for rel in remove:
                print("  no longer exported:", rel)
            if write or remove:
                return 1
            if figures:
                # The printer reads the tree's inputs, which match the exports here.
                printed = print_figures(formal, found, scratch / "printed", printer, timeout)
                differ = [rel for rel in printed
                          if not (formal / rel).is_file()
                          or (formal / rel).read_bytes() != (scratch / "printed" / rel).read_bytes()]
                for rel in differ:
                    print("  differs (printed):", rel)
                print(f"figures printed: {len(printed)}; differ: {len(differ)}")
                return 1 if differ else 0
            return 0
        for rel in write:
            target = formal / rel
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(found[rel], target)
        for rel in remove:
            (formal / rel).unlink()
        write, remove, unowned = compare(formal, found, programs)
        if write or remove or unowned:
            print(f"FAIL: the tree differs after writing: {write + remove + unowned}")
            return 1
        if figures:
            printed = print_figures(formal, found, formal, printer, timeout)
            print(f"figures printed: {len(printed)}")
        print("the tree matches the exports")
        return 0


TEST_DATA_ROOT = "Test/GordieHoweTest/Data/"
TEST_DATA_TARGET = "gordiehowe/tests/gordiehowe_int_equal_test"
TEST_DATA_FILTER = "GordieHoweIntEqual.*Export"
TEST_DATA = ("ConvEqualBatch", "ConvEqualDirect", "ConvIntEqualDirect", "ConvIntMulBatch",
             "ConvMulBatch", "FieldModAffine", "FieldModConv", "FieldModScalar", "ModOperator",
             "ModOperatorDirect", "ProductModConv", "ProductModConvBatch", "ProductModScalar",
             "ProductModScalarDirect")
TEST_DATA_FILES = ("Cert.ghc", "Cert.lean", "Data.lean", "Derivs.ghc", "Derivs.lean",
                   "FieldTable.lean", "GKR/A.ghc", "GKR/A.lean", "Honest/Nodes.ghc",
                   "Honest/Nodes.lean", "Params.lean", "Program.lean",
                   "Structure.ghc", "Structure.lean")


def test_data_files(export):
    """The test data of the export directory EXPORT, as {path below formal/: bytes}."""
    found = {}
    for program in TEST_DATA:
        base = export / GENERATED / program / "QROMParams"
        old = f"GordieHoweCerts.Generated.{program}.QROMParams.".encode()
        new = f"GordieHoweTest.Data.{program}.".encode()
        for name in TEST_DATA_FILES:
            source = base / name
            if not source.is_file():
                raise RuntimeError(f"no test data export of {program}/{name}")
            data = source.read_bytes()
            found[f"{TEST_DATA_ROOT}{program}/{name}"] = (
                data.replace(old, new) if name.endswith(".lean") else data)
    return found


def regenerate_test_data(build, formal, *, check=False, timeout=1800, scratch_parent=None):
    """The Lean tests' data from the compiler's test programs. Returns 0 when the tree matches."""
    target = build / TEST_DATA_TARGET
    if not target.is_file():
        raise RuntimeError(f"build this target first: {TEST_DATA_TARGET}")
    with tempfile.TemporaryDirectory(prefix="regenerate-test-data-", dir=scratch_parent) as folder:
        env = {k: v for k, v in os.environ.items() if not k.startswith(("GH_", "PQ_"))}
        env["GH_PRODUCT_MOD_EXPORT"] = folder
        result = subprocess.run([str(target), f"--gtest_filter={TEST_DATA_FILTER}"], cwd=folder,
                                env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                timeout=timeout, check=False)
        if result.returncode:
            tail = result.stdout.decode(errors="replace")[-2000:]
            raise RuntimeError(f"the test data export failed ({result.returncode}):\n{tail}")
        found = test_data_files(Path(folder))
    current = sorted(p.relative_to(formal).as_posix()
                     for program in TEST_DATA
                     for p in (formal / TEST_DATA_ROOT / program).rglob("*") if p.is_file())
    write = [rel for rel, data in sorted(found.items())
             if not (formal / rel).is_file() or (formal / rel).read_bytes() != data]
    remove = [rel for rel in current if rel not in found]
    print(f"{len(found)} test data files of {len(TEST_DATA)} programs; differ or new: "
          f"{len(write)}; no longer exported: {len(remove)}")
    if check:
        for rel in write:
            print("  differs:", rel)
        for rel in remove:
            print("  no longer exported:", rel)
        return 1 if write or remove else 0
    for rel in write:
        (formal / rel).parent.mkdir(parents=True, exist_ok=True)
        (formal / rel).write_bytes(found[rel])
    for rel in remove:
        (formal / rel).unlink()
    return 0


def regenerate_v2(build, parent, formal, timeout=1800, commit=None):
    """Every V2 export root below PARENT, recording COMMIT (default: the build's source commit),
    checked. Returns 0 when every root passes."""
    if parent == formal or formal in parent.parents:
        raise RuntimeError("the V2 roots are not written below formal/")
    if parent.exists() and any(parent.iterdir()):
        raise RuntimeError(f"{parent} is not empty")
    # The V2 roots are not checked in: they record the build's source commit, not the
    # placeholder.
    if commit is None:
        commit = export_application.source_commit(build)
    export_application.export_v2(build, export_application.V2_STEPS, parent, commit, RUN_ID,
                                 timeout)
    problems = [problem for profile in export_application.V2_PROFILES
                for problem in export_application.check_root(parent / profile, commit, RUN_ID)]
    for problem in problems:
        print("FAIL:", problem)
    print(f"{len(export_application.V2_PROFILES)} V2 roots below {parent}"
          + ("" if problems else "; each passes its checks"))
    return 1 if problems else 0


def main(argv=None):
    root = Path(__file__).resolve().parent.parent
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--build", type=Path, required=True, help="the C++ build directory")
    parser.add_argument("--formal", type=Path, default=root / "formal")
    parser.add_argument("--check", action="store_true", help="compare only; a difference fails")
    parser.add_argument("--jobs", type=int, default=4, help="exports at once")
    parser.add_argument("--timeout", type=int, default=1800, help="seconds per export")
    parser.add_argument("--scratch", type=Path, default=None, help="parent of the scratch directory")
    parser.add_argument("--print-figures", action="store_true",
                        help="run the Lean printer for the programs with figure choices")
    parser.add_argument("--printer", default=PRINTER,
                        help="the printer command, run from formal/ with ROOT OUT (split on spaces)")
    parser.add_argument("--v2", type=Path, default=None,
                        help="also write and check every V2 export root below this directory")
    parser.add_argument("--v2-commit", default=None,
                        help="the commit the V2 roots record (default: the build's source commit; "
                             "give it when the source is not a git checkout)")
    args = parser.parse_args(argv)
    try:
        status = regenerate(args.build.resolve(), args.formal.resolve(), check=args.check,
                            jobs=args.jobs, timeout=args.timeout, scratch_parent=args.scratch,
                            figures=args.print_figures, printer=tuple(args.printer.split()))
        status = max(status, regenerate_test_data(
            args.build.resolve(), args.formal.resolve(), check=args.check, timeout=args.timeout,
            scratch_parent=args.scratch))
        if args.v2 is not None:
            status = max(status, regenerate_v2(args.build.resolve(), args.v2.resolve(),
                                               args.formal.resolve(), args.timeout,
                                               args.v2_commit))
        return status
    except (RuntimeError, subprocess.TimeoutExpired) as error:
        print(f"FAIL: {error}")
        return 1


if __name__ == "__main__":
    sys.exit(main())
