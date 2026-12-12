#!/usr/bin/env python3
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

"""CPU against device-backend proving times of the bench executables.

Usage: python3 benchmarks/gpu_compare.py --build build-mlx --out DIR
         [--cases NAME,...|none] [--reps N] [--threads single,multi]
         [--gpu off,on] [--aggregate NAME=FLAGS]... [--list]

Runs each case (a bench executable of BUILD/bench with its flags) once per
variant, a variant being GH_THREADS (single, multi) and GH_GPU (off, on;
docs/gpu-prover.md), the variants of a case one after another. Every run is
a fresh process that proves --reps + 1 times; the first proof is dropped as
the warm-up and the rest give the medians. Writes DIR/runs.csv (one row per
case and variant) and DIR/summary.md (one row per case and thread mode, with
the speedup of GH_GPU=on over off), and keeps each run's output in DIR/logs.

A row's times: prove_ms is the prover's whole time (witness generation,
commitment and proving; for the issued aggregate, the aggregate's proof),
commit_ms its commitment phase alone, verify_ms the verifier's. peak_mib is
the process's largest resident set, from /usr/bin/time. The times are wall
clock on whatever else the machine is doing: run on an idle machine.
"""

import argparse
import csv
import os
import re
import statistics
import subprocess
import sys
from pathlib import Path

# name: (executable, flags, kind). kind proof: PQ_RESULT lines, one per
# proof. kind pqmdoc: PQMDOC_RUN lines. kind aggregate:
# ISSUED_STANDALONE_LEAVES lines.
CASES = {
    "payment-v2": ("aggregation_signed_bench", "bench --profile v2", "proof"),
    "payment-v2q": ("aggregation_signed_bench", "bench --profile v2q", "proof"),
    "odd-products-v2": ("aggregation_signed_bench",
                        "bench --profile v2 --odd-products", "proof"),
    "odd-products-v2q": ("aggregation_signed_bench",
                         "bench --profile v2q --odd-products", "proof"),
    "mldsa-emulated-v2": ("mldsa_emulated_bench", "bench --profile v2", "proof"),
    "mldsa-emulated-v2q": ("mldsa_emulated_bench", "bench --profile v2q", "proof"),
    "falcon-emulated-v2": ("falcon_emulated_bench", "bench --profile v2", "proof"),
    "falcon-emulated-v2q": ("falcon_emulated_bench", "bench --profile v2q", "proof"),
    "mldsa-native-v2": ("mldsa_native_bench", "bench --profile v2", "proof"),
    "mldsa-native-v2q": ("mldsa_native_bench", "bench --profile v2q", "proof"),
    "falcon-native-v2": ("falcon_native_bench", "bench --profile v2", "proof"),
    "falcon-native-v2q": ("falcon_native_bench", "bench --profile v2q", "proof"),
    "mdoc-v2": ("mdoc_bench", "bench --profile v2", "proof"),
    "mdoc-narrow": ("mdoc_bench", "bench --profile narrow", "proof"),
    "falcon-ring-1024-v2": ("falcon_ring_bench",
                            "bench --profile v2 --ring-size 1024", "proof"),
    "mldsa-ring-1024-v2": ("mldsa_ring_bench",
                           "bench --profile v2 --ring-size 1024", "proof"),
    "falcon-ring-1024-v2q": ("falcon_ring_bench",
                             "bench --profile v2q --ring-size 1024", "proof"),
    "pq-mdoc-fq-v2": ("pq_mdoc_bench",
                      "bench --profile v2 --attrs 1 --arm fq --warmups 0",
                      "pqmdoc"),
    "pq-mdoc-goldilocks-v2": (
        "pq_mdoc_bench",
        "bench --profile v2 --attrs 1 --arm goldilocks --warmups 0", "pqmdoc"),
    "pq-mdoc-fq-v2q": ("pq_mdoc_bench",
                       "bench --profile v2q --attrs 1 --arm fq --warmups 0",
                       "pqmdoc"),
    "pq-mdoc-goldilocks-v2q": (
        "pq_mdoc_bench",
        "bench --profile v2q --attrs 1 --arm goldilocks --warmups 0",
        "pqmdoc"),
    # The batched SHA-256 of a private message, at the V1 parameter sets
    # (the bench has no V2 layout for it).
    "sha256-32KiB-narrow": (
        "sha256_compare_bench",
        "bench --profile narrow --mode batched --bytes 32768", "proof"),
    "sha256-256KiB-narrow": (
        "sha256_compare_bench",
        "bench --profile narrow --mode batched --bytes 262144", "proof"),
    "sha256-32KiB-wide": (
        "sha256_compare_bench",
        "bench --profile wide --mode batched --bytes 32768", "proof"),
}

RESULT = re.compile(r"^PQ_RESULT (\S+) (\S+) (\S+) (\d+) (\d)$", re.M)
WITNESS = re.compile(r"^GH_RUN witness=(\S+) ", re.M)
ISSUED = re.compile(r"^ISSUED_STANDALONE_LEAVES .*?aggregate_bytes=(\d+) .*?"
                    r"prove_ms=(\S+) verify_ms=(\S+) .*?accepted=(\d)", re.M)
PQMDOC = re.compile(r"^PQMDOC_RUN .*? mode=single witness=(\S+) .*? "
                    r"commit=(\S+) prove=(\S+) .*? verify=(\S+) .*? "
                    r"bytes=(\d+)", re.M)
PEAK = re.compile(r"^\s*(\d+)\s+maximum resident set size", re.M)


def parse(kind, text):
    """Per-proof records of one run's output: dicts of ms, bytes and ok."""
    out = []
    if kind == "aggregate":
        for size, prove, verify, ok in ISSUED.findall(text):
            out.append({"prove_ms": float(prove), "commit_ms": 0.0,
                        "verify_ms": float(verify), "bytes": int(size),
                        "ok": ok == "1"})
        return out
    if kind == "pqmdoc":
        for witness, commit, prove, verify, size in PQMDOC.findall(text):
            out.append({"prove_ms": float(witness) + float(commit) + float(prove),
                        "commit_ms": float(commit), "verify_ms": float(verify),
                        "bytes": int(size), "ok": True})
        return out
    witness = [float(w) for w in WITNESS.findall(text)]
    results = RESULT.findall(text)
    for i, (commit, prove, verify, size, ok) in enumerate(results):
        w = witness[i] if len(witness) == len(results) else 0.0
        out.append({"prove_ms": w + float(commit) + float(prove),
                    "commit_ms": float(commit), "verify_ms": float(verify),
                    "bytes": int(size), "ok": ok == "1"})
    return out


def summarize(records):
    """Medians of a run's records after its first (the warm-up)."""
    kept = records[1:] if len(records) > 1 else records
    if not kept or not all(r["ok"] for r in records):
        return None
    return {k: statistics.median(r[k] for r in kept)
            for k in ("prove_ms", "commit_ms", "verify_ms", "bytes")}


def peak_mib(stderr):
    m = PEAK.search(stderr)
    if not m:
        return 0.0
    value = int(m.group(1))
    # macOS reports bytes, Linux's GNU time kilobytes.
    return value / (1 << 20) if sys.platform == "darwin" else value / 1024


def run_case(build, name, threads, gpu, reps, logs, extra):
    exe, flags, kind = extra.get(name) or CASES[name]
    cmd = [str(Path(build) / "bench" / exe)] + flags.split()
    if kind in ("proof", "pqmdoc"):
        cmd += ["--reps", str(reps + 1)]
    env = dict(os.environ, GH_THREADS=threads, GH_GPU=gpu)
    time_flag = "-l" if sys.platform == "darwin" else "-v"
    # An aggregate run proves once, so it is repeated as a process (at most
    # five times) and has no warm-up proof to drop.
    runs = min(reps, 5) if kind == "aggregate" else 1
    records, peak, log = [], 0.0, ""
    for _ in range(runs):
        proc = subprocess.run(["/usr/bin/time", time_flag] + cmd, env=env,
                              capture_output=True, text=True)
        log += proc.stdout + "\n--- stderr ---\n" + proc.stderr
        if proc.returncode != 0:
            records = []
            break
        records += parse(kind, proc.stdout)
        peak = max(peak, peak_mib(proc.stderr))
    (logs / f"{name}.{threads}.{gpu}.log").write_text(log)
    if kind == "aggregate" and records:
        records = [records[0]] + records  # summarize drops the first
    stats = summarize(records) if records else None
    if stats is None:
        return None
    stats["peak_mib"] = peak
    return stats


def summary_rows(rows):
    """One row per case and thread mode: off and on side by side."""
    table = {}
    for r in rows:
        table.setdefault((r["case"], r["threads"]), {})[r["gpu"]] = r
    out = []
    for (case, threads), by_gpu in table.items():
        off, on = by_gpu.get("off"), by_gpu.get("on")
        if not off or not on:
            continue
        out.append((case, threads, off["prove_ms"], on["prove_ms"],
                    off["prove_ms"] / on["prove_ms"], off["commit_ms"],
                    on["commit_ms"], off["bytes"], on["peak_mib"]))
    return out


def main():
    ap = argparse.ArgumentParser(description=__doc__.split("\n")[0])
    ap.add_argument("--build", default="build-mlx")
    ap.add_argument("--out", default="gpu-compare")
    ap.add_argument("--cases", default="")
    ap.add_argument("--reps", type=int, default=9)
    ap.add_argument("--threads", default="single,multi")
    ap.add_argument("--gpu", default="off,on")
    ap.add_argument("--aggregate", action="append", default=[],
                    metavar="NAME=FLAGS",
                    help="an issued-aggregate case: aggregation_issued_bench "
                         "FLAGS, timed from its ISSUED_STANDALONE_LEAVES lines")
    ap.add_argument("--list", action="store_true")
    args = ap.parse_args()
    extra = {}
    for spec in args.aggregate:
        name, flags = spec.split("=", 1)
        extra[name] = ("aggregation_issued_bench", flags, "aggregate")
    if args.list:
        for name in list(CASES) + list(extra):
            exe, flags, _ = extra.get(name) or CASES[name]
            print(f"{name}: {exe} {flags}")
        return 0
    # --cases none: the --aggregate cases alone.
    if args.cases == "none":
        names = []
    else:
        names = [n for n in args.cases.split(",") if n] or list(CASES)
    names += [n for n in extra if n not in names]
    unknown = [n for n in names if n not in CASES and n not in extra]
    if unknown:
        raise SystemExit(f"unknown cases: {unknown} (see --list)")
    out = Path(args.out)
    logs = out / "logs"
    logs.mkdir(parents=True, exist_ok=True)
    rows = []
    for name in names:
        for threads in args.threads.split(","):
            for gpu in args.gpu.split(","):
                stats = run_case(args.build, name, threads, gpu, args.reps,
                                 logs, extra)
                if stats is None:
                    print(f"{name} {threads} gpu={gpu}: FAILED (see logs)",
                          flush=True)
                    continue
                rows.append(dict(case=name, threads=threads, gpu=gpu, **stats))
                print(f"{name} {threads} gpu={gpu}: prove "
                      f"{stats['prove_ms']:.2f} ms, commit "
                      f"{stats['commit_ms']:.2f} ms", flush=True)
    fields = ["case", "threads", "gpu", "prove_ms", "commit_ms", "verify_ms",
              "bytes", "peak_mib"]
    with open(out / "runs.csv", "w", newline="") as f:
        w = csv.DictWriter(f, fieldnames=fields)
        w.writeheader()
        for r in rows:
            w.writerow({k: (f"{r[k]:.3f}" if isinstance(r[k], float) else r[k])
                        for k in fields})
    with open(out / "summary.md", "w") as f:
        f.write("| Case | Threads | Prove, CPU (ms) | Prove, device (ms) | "
                "Speedup | Commit, CPU (ms) | Commit, device (ms) | "
                "Proof (B) | Peak, device (MiB) |\n")
        f.write("|---|---|---|---|---|---|---|---|---|\n")
        for (case, threads, p0, p1, s, c0, c1, size, peak) in summary_rows(rows):
            f.write(f"| {case} | {threads} | {p0:.1f} | {p1:.1f} | {s:.2f}× | "
                    f"{c0:.1f} | {c1:.1f} | {int(size)} | {peak:.0f} |\n")
    print(f"wrote {out / 'runs.csv'} and {out / 'summary.md'}")
    return 0


if __name__ == "__main__":
    sys.exit(main())
