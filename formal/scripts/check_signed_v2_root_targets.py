#!/usr/bin/env python3
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

"""Check native signed A/H root RHS from physical measurement bytes."""

import argparse
import hashlib
from pathlib import Path

from check_signed_v2_gamma import FIX, NAME, PROOF_SHA256, gf128_mul
from check_signed_v2_a_batch_terminal import P, decode, encode, sub

A_NATIVE_SHA256 = "c92cba4d41a9b8a4208a2860e40964b20ca4429b30946423a1b9181de617f07e"
H_NATIVE_SHA256 = "f19d83983a586151e048cc27e6b0364aeb3c7fb22a433b138120508d21ffa8c6"


def read_native(path: Path, count: int, expected_sha: str) -> tuple[bytes, list[bytes]]:
    raw = path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == expected_sha
    assert len(raw) == 16 + 8 + 16*count
    assert int.from_bytes(raw[16:24], "little") == count
    return raw[:16], [raw[24+16*i:40+16*i] for i in range(count)]


def check_a(path: Path, proof: bytes) -> None:
    domain = proof[1328:59112]
    target, rows = read_native(path, 3, A_NATIVE_SHA256)
    t = decode(target)
    m = [decode(domain[6480+16*i:6496+16*i]) for i in range(2)]
    assert rows[:2] == [encode(x) for x in m]
    # Frobenius on Goldilocks^2 with basis x^2 = 7 is (a,b) -> (a,-b).
    conjugate = (m[1][0], -m[1][1] % P)
    assert rows[2] == encode(sub(sub(t, m[0]), conjugate))
    print("signed A root: both physical measurements and final RHS match native")


def check_h(path: Path, proof: bytes) -> None:
    domain = proof[59112:126796]
    target, rows = read_native(path, 11, H_NATIVE_SHA256)
    t = int.from_bytes(target, "little")
    m = [int.from_bytes(domain[6672+16*i:6688+16*i], "little")
         for i in range(8)]
    resp = int.from_bytes(domain[6656:6672], "little")
    assert rows[:8] == [x.to_bytes(16, "little") for x in m]
    twisted = 0
    for k, x in enumerate(m):
        for _ in range(16*k):
            x = gf128_mul(x, x)
        twisted ^= x
    assert rows[8] == (t ^ twisted).to_bytes(16, "little")
    assert rows[9] == resp.to_bytes(16, "little")
    assert rows[10] == gf128_mul(resp, resp).to_bytes(16, "little")
    print("signed H root: eight measurements, final RHS and Frobenius rows match native")


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--a", type=Path, required=True)
    ap.add_argument("--h", type=Path, required=True)
    a = ap.parse_args()
    proof = (FIX / f"{NAME}.proof").read_bytes()
    assert hashlib.sha256(proof).hexdigest() == PROOF_SHA256
    check_a(a.a, proof)
    check_h(a.h, proof)


if __name__ == "__main__":
    main()
