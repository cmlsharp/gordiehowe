"""Reproduce the native Keccak proof and dense SHA-256 fold measurements."""

import argparse
import csv
import gzip
import json
import os
from pathlib import Path
import statistics
import subprocess


def fields(line):
    return dict(word.split("=", 1) for word in line.split() if "=" in word)


def numeric(rows, key):
    return [float(row[key]) for row in rows]


def keccak_result(raw, profile, blocks, checkpoint):
    lines = raw.splitlines()
    timings = [line.split() for line in lines if line.startswith("PQ_RESULT ")]
    witness = [float(fields(line)["witness"]) for line in lines
               if line.startswith("GH_RUN ")]
    if len(timings) != 5 or len(witness) != 5 or any(t[5] != "1" for t in timings):
        raise ValueError("missing verified Keccak repetitions")
    batch = [fields(line) for line in lines if line.startswith("GH_BATCH ")]
    params = json.loads(next(line.removeprefix("PQ_PARAMS ") for line in lines
                             if line.startswith("PQ_PARAMS ")))
    front = params["half_params"].get("front_end", {})
    charges = [int(r["nonzero"]) for r in front.get("own_rounds", [])
               if r["name"] == "batch.terminal"]
    by_rep = [w + float(t[1]) + float(t[2]) for w, t in zip(witness, timings)]
    sizes = [int(t[4]) for t in timings]
    return {
        "profile": profile,
        "permutations": blocks,
        "checkpoint": checkpoint,
        "proof_bytes": statistics.median(sizes),
        "median_prover_ms": round(statistics.median(by_rep), 3),
        "median_verify_ms": round(statistics.median(float(t[3]) for t in timings), 3),
        "repetitions": len(timings),
        "keccak_degrees": "+".join(b["degree"] for b in batch),
        "skip_widths": "+".join(b["width"] for b in batch),
        "max_terminal_nz_numerator": max(charges, default=0),
    }


def table(path, rows):
    with path.open("w", newline="") as out:
        w = csv.DictWriter(out, fieldnames=rows[0].keys(), lineterminator="\n")
        w.writeheader()
        w.writerows(rows)


def payment_measurements(build, output):
    """Issue and independently verify five signed wallets per circuit."""
    env = dict(os.environ, GH_THREADS="single", GH_ROUND_TARGET="246")
    output.mkdir(exist_ok=True, parents=True)
    rows, logs = [], []
    for relation in ("preimage", "paths"):
        modes = [("SHA-256", "round", [])]
        if relation == "paths":
            modes.append(("SHA-256-compression", "round", ["--compress-parents"]))
        modes.extend(("SHA3-256", mode, ["--sha3-payment", "--sha3-checkpoint", mode])
                     for mode in ("round", "parity", "pair"))
        for hash_name, mode, flags in modes:
            opts = ["bench", "--profile", "v2", "--seed", "41", "--reps", "5", *flags]
            if relation == "paths":
                opts.append("--path-payment")
            if mode == "parity":
                opts.append("--check-binding")
            run = subprocess.run([build / "bench/aggregation_signed_bench", *opts],
                                 env=env, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                                 text=True)
            if run.returncode:
                raise RuntimeError(f"failed signed-wallet run: {opts}\n{run.stdout}")
            logs.append(f"===== {relation} {hash_name} {mode} =====\n{run.stdout}")
            lines = run.stdout.splitlines()
            timings = [line.split() for line in lines if line.startswith("PQ_RESULT ")]
            witness = [float(fields(line)["witness"]) for line in lines
                       if line.startswith("GH_RUN ")]
            if len(timings) != 5 or len(witness) != 5 or any(t[5] != "1" for t in timings):
                raise ValueError(f"incomplete signed-wallet run for {relation} {hash_name} {mode}")
            for rep, (w, t) in enumerate(zip(witness, timings), 1):
                rows.append({"relation": relation, "hash": hash_name, "checkpoint": mode,
                             "trial": rep, "proof_bytes": int(t[4]),
                             "prover_ms": round(w + float(t[1]) + float(t[2]), 3),
                             "verify_ms": round(float(t[3]), 3)})
    table(output / "signed-payments.csv", rows)
    (output / "signed-payments-raw.log.gz").write_bytes(
        gzip.compress("".join(logs).encode(), compresslevel=9, mtime=0))


def measurements(build, output):
    output.mkdir(exist_ok=True, parents=True)
    keccak, logs = [], []
    env = dict(os.environ, GH_THREADS="single")
    for profile in ("narrow", "v2", "wide", "v2q"):
        env.pop("GH_ROUND_TARGET", None)
        if profile == "v2":
            env["GH_ROUND_TARGET"] = "246"
        for count in (1, 8, 32):
            for mode in ("round", "parity", "pair"):
                opts = ["bench", "--profile", profile, "--perms", str(count),
                        "--checkpoint", mode, "--reps", "5", "--seed", "41",
                        "--params", "--report"]
                run = subprocess.run([build / "bench/hash_checkpoint_bench", *opts],
                                     env=env, stdout=subprocess.PIPE,
                                     stderr=subprocess.STDOUT, text=True, check=True)
                logs.append(f"===== {profile}-{mode}-{count}.log =====\n{run.stdout}")
                keccak.append(keccak_result(run.stdout, profile, count, mode))
    table(output / "keccak.csv", keccak)
    (output / "keccak-raw.log.gz").write_bytes(
        gzip.compress("".join(logs).encode(), compresslevel=9, mtime=0))
    sha_measurements(build, output)


def sha_measurements(build, output):
    output.mkdir(exist_ok=True, parents=True)
    rows, logs = [], []
    for n in (1, 2, 8, 32, 64):
        run = subprocess.run([build / "bench/sha256_block_fold_bench", "bench",
                              "--blocks", str(n), "--reps", "7"], text=True,
                             capture_output=True, check=True)
        logs.append(run.stdout)
        reps = [fields(line) for line in run.stdout.splitlines()]
        rows.append({"blocks": n, "gates_per_block": int(reps[0]["sites"]),
                     "rounds": int(reps[0]["rounds"]),
                     "sumcheck_bytes": int(reps[0]["sumcheck_bytes"]),
                     "trace_bytes": int(reps[0]["trace_bytes"]),
                     "joint_bytes": int(reps[0]["joint_bytes"]),
                     "joint_total_bytes": int(reps[0]["joint_total_bytes"]),
                     "median_prove_ms": statistics.median(numeric(reps, "prover_ms")),
                     "median_dense_verify_ms": statistics.median(numeric(reps, "dense_verify_ms")),
                     "median_stream_verify_ms": statistics.median(numeric(reps, "stream_verify_ms")),
                     "median_joint_prover_ms": statistics.median(numeric(reps, "joint_prover_ms")),
                     "median_joint_dense_verify_ms": statistics.median(numeric(reps, "joint_dense_verify_ms")),
                     "repetitions": len(reps)})
    table(output / "sha256.csv", rows)
    (output / "sha256-raw.log").write_text("".join(logs))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--build", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--sha-only", action="store_true",
                       help="measure only the disclosed and joint SHA-256 folds")
    group.add_argument("--payment-only", action="store_true",
                       help="measure signed V2 wallets with each payment hash and checkpoint policy")
    args = parser.parse_args()
    if args.payment_only:
        payment_measurements(args.build.resolve(), args.output)
    elif args.sha_only:
        sha_measurements(args.build.resolve(), args.output)
    else:
        measurements(args.build.resolve(), args.output)
