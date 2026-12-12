#!/usr/bin/env python3
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0
"""Check the device backend's provers against the CPU's, byte for byte.

Usage: check_device_backend.py SIGNED_BENCH ISSUED_BENCH FIXTURE_STEM

With a fixed seed the signed payment's proof is a function of the statement
and the seed alone, and the issued aggregate draws no randomness, so a prover
whose commitments and row extensions run on the device (GH_GPU=force:
every device path, whatever its size) must produce the CPU prover's bytes.
Checks, at the V2 ROM and QROM parameters (SHA-256 and SHA-384, the 128- and
256-bit fields):
  - the signed payment's GH_PROOF_DIGEST under GH_GPU=off and force;
  - the same after an injected device failure (GH_GPU_FAIL_AFTER), which the
    prover answers by proving again on the CPU;
  - that multi-threaded device proofs, whose randomness is per thread,
    verify, also after an injected failure on a pool thread;
and, for the two archived wallets, that the aggregate block is the same file
under GH_GPU=off, force, and force with an injected failure, and
multi-threaded (GH_THREADS=multi) with the device off and forced.
A build without a device backend ignores GH_GPU; the checks then compare the
CPU prover with itself and say so.
"""

import os
from pathlib import Path
import re
import subprocess
import sys
from tempfile import TemporaryDirectory


def run(cmd, **env):
    full = {**os.environ, "GH_THREADS": "single", **env}
    result = subprocess.run([str(c) for c in cmd], env=full,
                            capture_output=True, text=True)
    if result.returncode != 0:
        raise RuntimeError(f"{cmd} failed under {env}:\n{result.stdout}"
                           f"{result.stderr}")
    return result


def digests(text):
    return re.findall(r"^GH_PROOF_DIGEST (\S+) bytes=(\d+)", text, re.M)


def signed(exe, profile, target):
    cmd = [exe, "bench", "--profile", profile, "--seed", "41", "--reps", "2"]
    env = {"GH_ROUND_TARGET": target} if target else {}
    cpu = run(cmd, GH_GPU="off", **env)
    want = digests(cpu.stdout)
    if len(want) != 2 or want[0] != want[1]:
        raise RuntimeError(f"{profile}: the CPU digests {want}")
    device = run(cmd, GH_GPU="force", **env)
    on_device = "GH_GPU mode=force" in device.stdout
    if digests(device.stdout) != want:
        raise RuntimeError(f"{profile}: device digests {digests(device.stdout)}"
                           f" differ from the CPU's {want}")
    if on_device:
        failed = run(cmd, GH_GPU="force", GH_GPU_FAIL_AFTER="3", **env)
        if "device failure" not in failed.stderr:
            raise RuntimeError(f"{profile}: the injected failure did not fire")
        if digests(failed.stdout) != want:
            raise RuntimeError(f"{profile}: digests after a device failure "
                               f"{digests(failed.stdout)} differ from {want}")
    # Multi-threaded, the domains commit from the pool's threads, each with
    # its own randomness: the proofs must verify, also when a device call
    # made from a pool thread fails.
    for extra in ({}, {"GH_GPU_FAIL_AFTER": "2"}):
        multi = run([exe, "bench", "--profile", profile, "--reps", "2"],
                    GH_GPU="force", GH_THREADS="multi", **env, **extra)
        results = re.findall(r"^PQ_RESULT \S+ \S+ \S+ \d+ (\d)$",
                             multi.stdout, re.M)
        if results != ["1", "1"]:
            raise RuntimeError(f"{profile}: multi-threaded device proofs "
                               f"{results} under {extra}")
        if extra and on_device and "device failure" not in multi.stderr:
            raise RuntimeError(f"{profile}: the injected failure did not fire "
                               "on the pool")
    return on_device, want[0]


def issued(exe, fixture):
    stem = Path(fixture).resolve()
    second = stem.with_name("signed-v2-lane1-issued")
    with TemporaryDirectory() as directory:
        work = Path(directory)
        (work / "wallets.txt").write_text(
            f"{stem.with_suffix('.proof')}\n{second.with_suffix('.proof')}\n")
        (work / "payments.bin").write_bytes(
            stem.with_suffix(".statement").read_bytes()
            + second.with_suffix(".statement").read_bytes())
        blocks = {}
        # The outer prover draws no randomness and its threaded kernels
        # combine exact field sums, so the block is one file in every mode.
        variants = {"off": {"GH_GPU": "off"}, "force": {"GH_GPU": "force"},
                    "failed": {"GH_GPU": "force", "GH_GPU_FAIL_AFTER": "2"},
                    "multi": {"GH_GPU": "off", "GH_THREADS": "multi"},
                    "multi-force": {"GH_GPU": "force", "GH_THREADS": "multi"}}
        for name, env in variants.items():
            out = work / f"{name}.bin"
            result = run([exe, "private-leaves", "--profile", "v2",
                          "--leaf-only", "--rate-denominator", "8",
                          "--omit-terminal-coordinate", "--wallet-list",
                          work / "wallets.txt", "--statements-in",
                          work / "payments.bin", "--proof-out", out],
                         GH_ROUND_TARGET="246", **env)
            if (name == "failed" and "GH_GPU mode=force" in result.stdout
                    and "device failure" not in result.stderr):
                raise RuntimeError("the injected failure did not fire")
            blocks[name] = out.read_bytes()
        for name, block in blocks.items():
            if block != blocks["off"]:
                raise RuntimeError(f"the aggregate block under {name} differs "
                                   "from the single-threaded CPU prover's")
        # A fresh CPU process verifies the device's block.
        run([exe, "private-leaves", "--profile", "v2", "--leaf-only",
             "--rate-denominator", "8", "--omit-terminal-coordinate",
             "--verify-in", work / "force.bin", "--statements-in",
             work / "payments.bin"], GH_GPU="off", GH_ROUND_TARGET="246")
        return len(blocks["off"])


def main():
    if len(sys.argv) != 4:
        raise SystemExit(__doc__)
    signed_exe, issued_exe, fixture = sys.argv[1:]
    on_device = False
    for profile, target in (("v2", "246"), ("v2q", "")):
        on_device, digest = signed(signed_exe, profile, target)
        print(f"signed payment, {profile}: {digest[0]} ({digest[1]} bytes)")
    size = issued(issued_exe, fixture)
    print(f"issued aggregate of two wallets: {size} bytes")
    print("device backend: " + ("identical to the CPU" if on_device else
                                "not in this build (CPU compared with itself)"))


if __name__ == "__main__":
    main()
