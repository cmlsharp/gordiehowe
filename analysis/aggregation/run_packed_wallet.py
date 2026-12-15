#!/usr/bin/env python3
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0
"""Produce a complete signed V2 aggregate, then verify the saved file afresh.

Run from the repository root with a Release aggregation_issued_bench.
The output directory holds the packet, statements, raw logs and result.json.
"""

import argparse
import hashlib
import json
import os
from pathlib import Path
import platform
import subprocess
import sys
import tempfile
import time

from packed_wallet_model import power_of_two, wallet_plan, wallet_wire


def digest(path):
    with path.open("rb") as data:
        return hashlib.file_digest(data, "sha256").hexdigest()


def parse(text, prefix):
    lines = [line for line in text.splitlines() if line.startswith(prefix + " ")]
    if len(lines) != 1:
        raise ValueError(f"expected one {prefix} record")
    return dict(token.split("=", 1) for token in lines[0].split()[1:])


def measure(command, env, out, name):
    """Get the RSS of exactly one child, independently for each pass."""
    logfile = out / (name + ".log")
    start = time.monotonic()
    print(f"Running {name}", flush=True)
    with logfile.open("wb") as log, subprocess.Popen(
            command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT, env=env) as child:
        for line in child.stdout:
            log.write(line)
            if line.startswith((b"ISSUED_", b"PACKED_WALLET ")):
                log.flush()
                print(line.decode().strip(), flush=True)
        _, status, usage = os.wait4(child.pid, 0)
        child.returncode = os.waitstatus_to_exitcode(status)
    if child.returncode:
        raise RuntimeError(f"{name} exited with {child.returncode}, see {logfile}")
    rss = usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024)
    return dict(command=command, wall_s=time.monotonic()-start, peak_rss_bytes=rss)


def check_result(plan, data, fresh, packet_bytes, statement_bytes, early=False):
    lanes = plan["lanes"]
    if any(int(row["accepted"]) != 1 or int(row["lanes"]) != lanes for row in (data, fresh)):
        raise ValueError("unexpected verification result")
    if (int(fresh["bytes"]) != packet_bytes or int(data["aggregate_bytes"]) != packet_bytes
            or statement_bytes != 1344*lanes):
        raise ValueError("saved output lengths differ from the benchmark")
    count = int(data["sha_blocks"])
    words = power_of_two((count+2)//3)*8192 if early else power_of_two(count)*2048
    if (int(data["binary_words"]) != words or
            int(data["odd_words"]) != plan["odd_words"]):
        raise ValueError("unexpected proof dimensions")
    parts = wallet_wire(lanes, count, worst=True, early=early)
    if (sum(int(data[k]) for k in parts) != packet_bytes or
            any(int(data[k]) > limit for k, limit in parts.items()) or
            int(data["retained_bytes"]) != plan["retained_bytes"] or
            int(data["roots_and_counts"]) != 1088):
        raise ValueError("aggregate breakdown disagrees with the wire model")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--bench", type=Path, default=Path("build/bench/aggregation_issued_bench"))
    parser.add_argument("--lanes", type=int, help="defaults to 256 or the supplied statement count")
    parser.add_argument("--seed", type=int, default=41)
    parser.add_argument("--wallet-list", type=Path)
    parser.add_argument("--statements-in", type=Path)
    parser.add_argument("--out", type=Path, help="new directory, defaults to a unique local directory")
    parser.add_argument("--plan", action="store_true", help="check admission and exit before issuance")
    parser.add_argument("--rounds", action="store_true", help="also prove early GKR round messages")
    args = parser.parse_args()
    if bool(args.wallet_list) != bool(args.statements_in):
        parser.error("supply --wallet-list and --statements-in together")
    lanes = args.lanes
    source = ["--seed", str(args.seed)]
    if args.wallet_list:
        count, rem = divmod(args.statements_in.stat().st_size, 1344)
        if rem or (lanes is not None and count != lanes):
            parser.error("ordered statements do not match the block size")
        lanes = count
        source = ["--wallet-list", str(args.wallet_list.resolve()),
                  "--statements-in", str(args.statements_in.resolve())]
    if lanes is None:
        lanes = 256
    try:
        plan = wallet_plan(lanes, args.rounds)
    except ValueError as error:
        parser.error(str(error))
    env = dict(os.environ, GH_THREADS=os.getenv("GH_THREADS", "multi"), GH_ROUND_TARGET="246")
    base = [str(args.bench.resolve()), "private-leaves", "--profile", "v2",
            "--packed-rounds" if args.rounds else "--packed-wallet",
            "--lanes", str(lanes)]
    raw = subprocess.check_output([*base, "--plan"], env=env, text=True)
    if {k: int(v) for k, v in parse(raw, "ISSUED_PACKED_WALLET").items()} != plan:
        raise ValueError("C++ and Python admission estimates disagree")
    print(raw.strip(), flush=True)
    print("Expected complete packet at maximum dimensions", sum(wallet_wire(lanes, early=args.rounds).values()),
          "bytes", flush=True)
    if args.plan:
        return
    if args.out is None:
        out = Path(tempfile.mkdtemp(prefix="packed-wallet-", dir=".")).resolve()
    else:
        out = args.out.resolve()
        out.mkdir(parents=True)
    print(f"Saving results in {out}", flush=True)
    packet, statements = out / "block.bin", out / "block.st"
    metadata = dict(plan=plan, platform=platform.platform(), cpu=platform.processor(),
                    logical_cores=os.cpu_count(), bench_sha256=digest(args.bench),
                    threads=env["GH_THREADS"], round_target=env["GH_ROUND_TARGET"])
    (out / "plan.json").write_text(json.dumps(metadata, indent=2) + "\n")
    producer = measure([*base, *source, "--proof-out", str(packet),
                        "--statements-out", str(statements)], env, out, "produce")
    data = parse((out / "produce.log").read_text(), "ISSUED_BOTH")
    if args.statements_in and digest(args.statements_in) != digest(statements):
        raise ValueError("external statements changed")
    verifier = measure([*base, "--verify-in", str(packet), "--statements-in", str(statements)],
                       env, out, "verify")
    fresh = parse((out / "verify.log").read_text(), "ISSUED_FILE_VERIFY")
    size = packet.stat().st_size
    check_result(plan, data, fresh, size, statements.stat().st_size, args.rounds)
    original = int(data["input_bytes"])
    ratio = original / size
    result = dict(metadata, producer=producer, verifier=verifier, timing_and_sizes=data,
                  fresh=fresh, packet_sha256=digest(packet), statements_sha256=digest(statements),
                  net_saved_bytes=original-size, compression=ratio)
    (out / "result.json").write_text(json.dumps(result, indent=2) + "\n")
    print(f"Verified {lanes} wallets, {original:,} -> {size:,} bytes ({ratio:.3f}x)")
    print(f"Peak RSS including setup, producer {producer['peak_rss_bytes']/1e9:.3f} GB, "
          f"fresh verifier {verifier['peak_rss_bytes']/1e9:.3f} GB")


if __name__ == "__main__":
    main()
