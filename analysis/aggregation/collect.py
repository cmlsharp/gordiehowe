"""Collect native calibration and trace records for the payment study."""

import argparse
import csv
import json
import os
from pathlib import Path
import subprocess


PROFILES = ("narrow", "v2", "wide", "v2q")
TARGETS = {"v2": "246", "v2q": "502"}
HERE = Path(__file__).resolve().parent


def fields(line):
    return dict(item.split("=", 1) for item in line.split()[1:])


def records(path, tag):
    return [line for line in path.read_text().splitlines() if line.startswith(tag + " ")]


def measure(log, build, profile, program, args, seed, reps):
    if build is None:
        return
    env = os.environ.copy()
    env["GH_THREADS"] = "single"
    env.pop("GH_ROUND_TARGET", None)
    if profile in TARGETS:
        env["GH_ROUND_TARGET"] = TARGETS[profile]
    cmd = [str(build / "bench" / program), "bench", "--profile", profile,
           "--reps", str(reps), "--seed", str(seed), "--params", *args]
    with log.open("w") as out:
        subprocess.run(cmd, stdout=out, stderr=subprocess.STDOUT, env=env, check=True)


def timing_rows(log, geometry_log, profile, workload, count, *, odd_bandwidth=False):
    params = [json.loads(row.split(" ", 1)[1])["half_params"]
              for row in records(geometry_log, "PQ_PARAMS")]
    # The compact-wire scenario stores separate binary and odd-field tables.
    cells = {src["field"]["characteristic"]: src["ligero"]["nw"] for src in params}
    binary = next((src for src in params if src["field"]["characteristic"] == 2), None)
    encoded = (binary["ligero"]["nrow"] * binary["ligero"]["block_enc"] *
               binary["field"]["bytes"]) if binary else ""
    odd_encoded = sum(p["ligero"]["nrow"] * p["ligero"]["block_enc"] * p["field"]["bytes"]
                      for p in params if p["field"]["characteristic"] != 2)
    rows, results = records(log, "GH_RUN"), records(log, "PQ_RESULT")
    digests = records(log, "GH_PROOF_DIGEST")
    if len(rows) != 5 or len(results) != 5 or len(digests) != 5:
        raise ValueError(f"{log} must contain five completed proof runs")
    for i, (row, result, digest) in enumerate(zip(rows, results, digests), 1):
        _, commit, prove, verify, nbytes, accepted = result.split()
        if accepted != "1" or int(nbytes) != int(fields(row)["bytes"]):
            raise ValueError(f"invalid proof in {log}")
        yield dict(profile=profile, workload=workload, count=count, run=i,
                   witness_ms=fields(row)["witness"], commit_ms=f"{float(commit):.6f}",
                   prove_ms=f"{float(prove):.6f}", verify_ms=f"{float(verify):.6f}",
                   proof_bytes=nbytes, digest=digest.split()[1], binary_cells=cells.get(2, ""),
                   odd_cells=sum(v for characteristic, v in cells.items() if characteristic != 2)
                   if params else "", binary_encoded_bytes=encoded,
                   **({"odd_encoded_bytes": odd_encoded,
                       "binary_queries": binary["ligero"]["nreq"] if binary else 0}
                      if odd_bandwidth else {}))


def write(path, rows):
    with path.open("w", newline="") as out:
        writer = csv.DictWriter(out, fieldnames=rows[0].keys(), lineterminator="\n")
        writer.writeheader()
        writer.writerows(rows)


def trace_row(log, profile, seed, timed_digest):
    trace, = records(log, "GH_AGG_TRACE")
    result, = records(log, "PQ_RESULT")
    digest, = records(log, "GH_PROOF_DIGEST")
    if result.split()[-1] != "1":
        raise ValueError(f"invalid traced proof in {log}")
    if seed == 41 and digest.split()[1] != timed_digest:
        raise ValueError(f"instrumentation changed the proof in {log}")
    return dict(profile=profile, seed=seed, proof_bytes=result.split()[-2],
                digest=digest.split()[1], **fields(trace))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--logs", type=Path, required=True)
    parser.add_argument("--build", type=Path, help="run the uninstrumented benchmarks")
    parser.add_argument("--trace-build", type=Path, help="run a separately instrumented build")
    parser.add_argument("--output", type=Path, default=HERE)
    parser.add_argument("--signed-payments", action="store_true",
                        help="collect joint payment/signature proofs and odd-field kernels")
    args = parser.parse_args()
    args.logs.mkdir(parents=True, exist_ok=True)
    args.output.mkdir(parents=True, exist_ok=True)
    timings, traces = [], []
    if args.signed_payments:
        for profile in PROFILES:
            for workload, program, count, flags in (
                ("payment-control", "aggregation_hash_bench", 150, ["--blocks", "150"]),
                ("signed", "aggregation_signed_bench", 150, []),
                ("odd-products", "aggregation_signed_bench", 131072, ["--odd-products"]),
            ):
                log = args.logs / f"gh-{workload}-{profile}.log"
                measure(log, args.build, profile, program, flags, 41, 5)
                timings.extend(timing_rows(log, log, profile, workload, count, odd_bandwidth=True))
            first = next(r for r in timings if r["profile"] == profile and r["workload"] == "signed")
            for seed in (41, 42, 43):
                log = args.logs / f"gh-signed-trace-{profile}-{seed}.log"
                measure(log, args.trace_build, profile, "aggregation_signed_bench", [], seed, 1)
                traces.append(trace_row(log, profile, seed, first["digest"]))
        write(args.output / "signed-timings.csv", timings)
        write(args.output / "signed-traces.csv", traces)
        return
    for profile in PROFILES:
        for workload, count in (("sha", 150), ("sha", 512), ("products", 32768),
                                ("products", 131072), ("keccak", 128), ("auth", 1)):
            if workload == "sha":
                name, program = f"input-{count}", "aggregation_hash_bench"
                flags = ["--blocks", str(count)]
            elif workload == "auth":
                name, program, flags = "auth", "mldsa_emulated_bench", []
            else:
                name, program = f"kernel-{workload}-{count}", "aggregation_kernel_bench"
                flags = ["--op", workload, "--count", str(count)]
            log = args.logs / f"gh-{name}-{profile}.log"
            measure(log, args.build, profile, program, flags, 41, 5)
            geometry = log
            if not records(log, "PQ_PARAMS"):
                size = "-32768" if count == 32768 else ""
                geometry = args.logs / f"gh-geometry-{workload}{size}-{profile}.log"
            timings.extend(timing_rows(log, geometry, profile, workload, count))
        for seed in (41, 42, 43):
            log = args.logs / f"gh-final-{profile}-{seed}.log"
            measure(log, args.trace_build, profile, "aggregation_hash_bench", ["--blocks", "150"], seed, 1)
            first = next(r for r in timings if r["profile"] == profile and r["workload"] == "sha"
                         and r["count"] == 150)
            traces.append(trace_row(log, profile, seed, first["digest"]))
    write(args.output / "timings.csv", timings)
    write(args.output / "traces.csv", traces)


if __name__ == "__main__":
    main()
