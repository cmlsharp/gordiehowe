#!/usr/bin/env python3
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0
"""Write and check the export root of one application at one profile.

    export_application.py --build BUILD --application NAME --profile PROFILE --root DIR

The published profiles (narrow, wide) run the application's bench executable
(BUILD/bench/<target> export) into DIR. A V2 profile runs the application's export test, which
writes DIR/<profile> and checks the written modules against the compiled system. Either way the
written root is then checked here: every program states the description format, has its
parameters wherever it has its data, has no tableau module, and records the given provenance.
--list prints the applications and profiles.

The provenance is the commit and run id given (--commit, --run-id). Without --commit a published
root records the placeholder EXPORTER_COMMIT (the checked-in trees are compared byte for byte), and
a V2 root records the commit of the build's C++ source (source_commit), which the V2 roots are not
checked in to compare against.

scripts/regenerate_exports.py --v2 DIR writes every V2 root through the same table.
"""

import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

FORMAT_LINE = "gh_format 7"

# The published applications: name -> (bench target, its options).
PUBLISHED = {
    "falcon-emulated": ("falcon_emulated_bench", ()),
    "falcon-native": ("falcon_native_bench", ()),
    "falcon-ring": ("falcon_ring_bench", ("--ring-size", "64")),
    "mldsa-emulated": ("mldsa_emulated_bench", ()),
    "mldsa-native": ("mldsa_native_bench", ()),
    "mldsa-ring": ("mldsa_ring_bench", ("--ring-size", "64")),
    "pq-mdoc": ("pq_mdoc_bench", ("--attrs", "1")),
    "mdoc": ("mdoc_bench", ()),
    "rsa-pkcs1": ("rsa_pkcs1_bench", ("--configs", "auto:9:2048:batched:2:narrow")),
    "sha256": ("sha256_compare_bench", ()),
    "sha256-batched": ("sha256_compare_bench", ("--mode", "batched")),
    "keccak": ("keccak_compare_bench", ()),
}
PUBLISHED_PROFILES = ("narrow", "wide")

# The V2 roots, in write order: (profile, application, test executable below BUILD, its filter).
# A later step of a profile adds to the root the earlier ones wrote.
COMBOS = "gordiehowe/examples/mldsa/v2_stage_combos_test"
STRENGTH = "gordiehowe/examples/mldsa/v2_stage_strength_test"
FALCON = "gordiehowe/examples/falcon/falcon_v2_stage_export_test"
SMALL = "gordiehowe/tests/gordiehowe_v2_small_export_test"
RINGS = "gordiehowe/examples/rings/ring_v2_export_test"
V2_STEPS = (
    ("v2-stage-a", "mldsa-emulated", COMBOS, "V2StageCombos.ExportStageA"),
    ("v2-stage-a-seal", "mldsa-emulated", COMBOS, "V2StageCombos.ExportStageASeal"),
    ("v2q-stage-a", "mldsa-emulated", COMBOS, "V2StageCombos.ExportV2QStageA"),
    ("v2-stage-a-tail", "mldsa-emulated", COMBOS,
     "V2StageCombos.ExportStageATail:V2StageCombos.ExportModularTail"),
    ("v2-export-targets", "mldsa-emulated", COMBOS,
     "V2StageCombos.ExportFullV2:V2StageCombos.ExportModularFullV2"),
    ("v2-export-targets", "mldsa-emulated", COMBOS, "V2StageCombos.ExportModularFullV2OwnTarget"),
    ("v2-stage-a-small", "small", SMALL, "*"),
    ("v2-stage-a", "falcon-emulated", FALCON, "FalconV2Stage.ExportStageA"),
    ("v2-stage-a-tail", "falcon-emulated", FALCON, "FalconV2Stage.ExportStageATail"),
    ("v2-export-targets", "falcon-emulated", FALCON, "FalconV2Stage.ExportFullV2"),
    ("v2", "falcon-emulated", FALCON, "FalconV2Stage.ExportFullV2OwnTarget"),
    ("v2-native", "falcon-native", "gordiehowe/examples/falcon/falcon_native_test",
     "FalconNativeV2.ShippedProfileExport"),
    ("v2-native", "mldsa-native", "gordiehowe/examples/mldsa/mldsa_native_test",
     "MLDSANativeV2.ShippedProfileExport"),
    ("v2-stage-a-lookup2", "mldsa-emulated", STRENGTH, "V2StageStrength.Lookup2"),
    ("v2-stage-a-strength", "mldsa-emulated", STRENGTH, "V2StageStrength.OwnTarget"),
    ("v2", "mldsa-emulated", STRENGTH, "V2StageStrength.FullFormat"),
    ("v2q-native", "mldsa-native", "gordiehowe/examples/mldsa/mldsa_native_test",
     "MLDSANativeV2.ShippedProfileExportV2Q"),
    ("v2q", "mldsa-emulated", STRENGTH, "V2StageStrength.FullFormatV2Q"),
    ("v2q-native", "falcon-native", "gordiehowe/examples/falcon/falcon_native_test",
     "FalconNativeV2.ShippedProfileExportV2Q"),
    ("v2q", "falcon-emulated", FALCON, "FalconV2Stage.ExportFullV2Q"),
    ("v2-ring", "mldsa-ring", RINGS, "RingV2Export.MLDSA44V2"),
    ("v2-ring", "falcon-ring", RINGS, "RingV2Export.Falcon512V2"),
    ("v2q-ring", "mldsa-ring", RINGS, "RingV2Export.MLDSA44V2Q"),
    ("v2q-ring", "falcon-ring", RINGS, "RingV2Export.Falcon512V2Q"),
    ("v2-mdl", "mdoc", "gordiehowe/examples/mdoc/mdoc_link_test",
     "ExponentLinkMdoc.ShippedProfileExport"),
    # The linked test systems, formal's fixtures of the link in the exponent (not applications).
    ("v2-link-exact", "link-exact", "gordiehowe/tests/gordiehowe_link_test",
     "ExponentLinkExactFixture.Export"),
    ("v2-link-rescaled", "link-rescaled", "gordiehowe/examples/mdoc/mdoc_link_test",
     "ExponentLink.FixtureExport"),
    # The degree-4 batch under the linear terminal, formal's fixture of the degree-D terminal
    # (not an application).
    ("v2-quartic", "quartic", "gordiehowe/tests/gordiehowe_degree_d_export_test",
     "DegreeDExport.Export"),
    ("v2-quartic-gf128", "quartic-gf128", "gordiehowe/tests/gordiehowe_degree_d_export_test",
     "DegreeDExport.ExportGF128"),
    ("v2-quartic-gf128-free", "quartic-gf128-free",
     "gordiehowe/tests/gordiehowe_degree_d_export_test", "DegreeDExport.ExportGF128Free"),
    # The smallest relation over GF(2^256), formal's fixtures of the exported packing edges (not
    # applications).
    ("qrom-bit-not", "bit-not", "gordiehowe/tests/gordiehowe_bit_not_export_test",
     "BitNotExport.Default"),
    ("qrom-bit-not-tower", "bit-not-tower", "gordiehowe/tests/gordiehowe_bit_not_export_test",
     "BitNotExport.Tower"),
    ("qrom-bit-not-chain2", "bit-not-chain2", "gordiehowe/tests/gordiehowe_bit_not_export_test",
     "BitNotExport.Chain2"),
    ("qrom-bit-not-chain4", "bit-not-chain4", "gordiehowe/tests/gordiehowe_bit_not_export_test",
     "BitNotExport.Chain4"),
    ("qrom-bit-not-chain8", "bit-not-chain8", "gordiehowe/tests/gordiehowe_bit_not_export_test",
     "BitNotExport.Chain8"),
    ("qrom-bit-not-byte", "bit-not-byte", "gordiehowe/tests/gordiehowe_bit_not_export_test",
     "BitNotExport.Byte"),
    ("qrom-bit-not-nibble", "bit-not-nibble", "gordiehowe/tests/gordiehowe_bit_not_export_test",
     "BitNotExport.Nibble"),
)
V2_PROFILES = tuple(dict.fromkeys(step[0] for step in V2_STEPS))
# The profiles of test fixtures, not applications: --list leaves them out.
FIXTURE_PROFILES = ("v2-link-exact", "v2-link-rescaled", "v2-quartic", "v2-quartic-gf128",
                    "v2-quartic-gf128-free", "qrom-bit-not", "qrom-bit-not-tower",
                    "qrom-bit-not-chain2", "qrom-bit-not-chain4", "qrom-bit-not-chain8",
                    "qrom-bit-not-byte", "qrom-bit-not-nibble")


def source_commit(build):
    """The commit of the C++ source BUILD was configured from (its CMakeCache.txt's source
    directory, else this script's checkout), with "-dirty" when lib/ differs from it."""
    source = Path(__file__).resolve().parent
    cache = build / "CMakeCache.txt"
    if cache.is_file():
        found = re.search(r"(?m)^CMAKE_HOME_DIRECTORY:INTERNAL=(.*)$", cache.read_text())
        if found:
            source = Path(found.group(1))
    def git(*command):
        return subprocess.run(["git", "-C", str(source), *command], stdout=subprocess.PIPE,
                              stderr=subprocess.DEVNULL, check=False)
    head = git("rev-parse", "HEAD")
    if head.returncode:
        raise RuntimeError(f"{source} is not a git checkout: no commit to record")
    top = git("rev-parse", "--show-toplevel").stdout.decode().strip()
    dirty = git("diff", "--quiet", "HEAD", "--", f"{top}/lib").returncode != 0
    return head.stdout.decode().strip() + ("-dirty" if dirty else "")


def clean_env():
    env = {k: v for k, v in os.environ.items() if not k.startswith(("GH_", "PQ_"))}
    env["GH_THREADS"] = "single"
    return env


def run(command, env, cwd, timeout):
    result = subprocess.run(command, cwd=cwd, env=env, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, timeout=timeout, check=False)
    if result.returncode:
        tail = result.stdout.decode(errors="replace")[-3000:]
        raise RuntimeError(f"failed ({result.returncode}): {' '.join(command)}\n{tail}")


def export_published(build, application, profile, root, commit, run_id, options=(), timeout=1800):
    """One published application's export into ROOT."""
    target, fixed = PUBLISHED[application]
    root.mkdir(parents=True, exist_ok=True)
    run([str(build / "bench" / target), "export", "--profile", profile, "--dir", str(root),
         "--commit", commit, "--run-id", run_id, *fixed, *options], clean_env(), root, timeout)


def export_v2(build, steps, parent, commit, run_id, timeout=1800):
    """The V2 steps STEPS, in order, into PARENT/<profile>."""
    parent.mkdir(parents=True, exist_ok=True)
    env = clean_env()
    env.update({"GH_V2_EXPORT_DIR": str(parent), "GH_V2_EXPORT_COMMIT": commit,
                "GH_V2_EXPORT_RUN": run_id})
    written = {p.name for p in parent.iterdir() if p.is_dir()}
    for profile, application, executable, pattern in steps:
        run([str(build / executable), f"--gtest_filter={pattern}"], env, parent, timeout)
        written.add(profile)
        # A step writes its own profile's root (its parameter set's id) or none (a test of the
        # export only), and no other.
        stray = sorted(p.name for p in parent.iterdir() if p.is_dir() and p.name not in written)
        if stray:
            raise RuntimeError(f"{executable} {pattern}: writes {' '.join(stray)}, not {profile}")
        print(f"exported {application} {profile}", flush=True)


def check_root(root, commit, run_id):
    """The problems of the export root ROOT, as messages."""
    problems = []
    generated = root / "GordieHoweCerts" / "Generated"
    programs = sorted(generated.rglob("Program.lean")) if generated.is_dir() else []
    if not programs:
        return [f"{root}: no program"]
    for program in programs:
        base = program.parent
        rel = base.relative_to(generated).as_posix()
        if not re.search(rf"(?m)^{FORMAT_LINE}$", program.read_text()):
            problems.append(f"{rel}: Program.lean does not state {FORMAT_LINE}")
        params = base / "Params.lean"
        if params.is_file():
            if not re.search(rf"(?m)^{FORMAT_LINE}$", params.read_text()):
                problems.append(f"{rel}: Params.lean does not state {FORMAT_LINE}")
        elif (base / "Data.lean").is_file():
            problems.append(f"{rel}: data without parameters")
        if (base / "Tableau.lean").exists():
            problems.append(f"{rel}: a tableau module")
        for path in sorted(base.rglob("*.lean")):
            text = path.read_text()
            for found in re.findall(r"(?m)^- C\+\+ commit: `([^`]*)`$", text):
                if found != commit:
                    problems.append(f"{path.relative_to(root)}: C++ commit {found}")
            for found in re.findall(r"(?m)^- bench run: `([^`]*)`$", text):
                if found != run_id:
                    problems.append(f"{path.relative_to(root)}: bench run {found}")
    return problems


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__,
                                     formatter_class=argparse.RawDescriptionHelpFormatter)
    parser.add_argument("--build", type=Path, help="the C++ build directory")
    parser.add_argument("--application")
    parser.add_argument("--profile")
    parser.add_argument("--root", type=Path, help="the directory the export root goes to")
    parser.add_argument("--commit", default=None,
                        help="the commit recorded (default: EXPORTER_COMMIT for a published "
                             "root, the build's source commit for a V2 root)")
    parser.add_argument("--run-id", default="exports")
    parser.add_argument("--timeout", type=int, default=1800, help="seconds per executable")
    parser.add_argument("--list", action="store_true", help="the applications and profiles")
    parser.add_argument("options", nargs="*", help="further options of a published export")
    args = parser.parse_args(argv)
    if args.list:
        for name in PUBLISHED:
            print(name, *PUBLISHED_PROFILES)
        apps = [s for s in V2_STEPS if s[0] not in FIXTURE_PROFILES]
        for name in dict.fromkeys(step[1] for step in apps):
            print(name, *dict.fromkeys(s[0] for s in apps if s[1] == name))
        return 0
    if not (args.build and args.application and args.profile and args.root):
        parser.error("--build, --application, --profile and --root are required")
    build, root = args.build.resolve(), args.root.resolve()
    try:
        if args.profile in PUBLISHED_PROFILES:
            if args.application not in PUBLISHED:
                raise RuntimeError(f"no published application {args.application}")
            if args.commit is None:
                args.commit = "EXPORTER_COMMIT"
            export_published(build, args.application, args.profile, root, args.commit,
                             args.run_id, args.options, args.timeout)
            written = root
        else:
            steps = [s for s in V2_STEPS if s[:2] == (args.profile, args.application)]
            if not steps:
                raise RuntimeError(f"no export of {args.application} at {args.profile}")
            if args.commit is None:
                args.commit = source_commit(build)
            export_v2(build, steps, root, args.commit, args.run_id, args.timeout)
            written = root / args.profile
        problems = check_root(written, args.commit, args.run_id)
    except (RuntimeError, subprocess.TimeoutExpired) as error:
        print(f"FAIL: {error}")
        return 1
    for problem in problems:
        print("FAIL:", problem)
    if not problems:
        print(f"the export root {written} passes its checks")
    return 1 if problems else 0


if __name__ == "__main__":
    sys.exit(main())
