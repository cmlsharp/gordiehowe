#!/usr/bin/env python3
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

"""Reconstruct the signed V2 main transcript from the payment and proof bytes.

The three challenge write-backs are checked separately by the Lean
`check_signed_v2_points.lean` script, which recomputes their SHA/cSHAKE bytes.
"""

from __future__ import annotations

import hashlib
from pathlib import Path

FIX = Path(__file__).resolve().parents[2] / "analysis" / "fixtures"
NAME = "signed-v2-seed41"


def le64(n: int) -> bytes:
    return n.to_bytes(8, "little")


def bstr(data: bytes) -> bytes:
    return b"\x00" + le64(len(data)) + data


def arr(n: int, data: bytes) -> bytes:
    assert len(data) == 16 * n
    return b"\x02" + le64(n) + data


def bind(degree: int, original: int, subfield: int, prefix: int) -> bytes:
    return bstr(b"experimental/relative-input-packing/v1\x00") + bstr(
        b"".join(le64(x) for x in (degree, original, subfield, prefix))
    )


def main() -> None:
    proof = (FIX / f"{NAME}.proof").read_bytes()
    statement = (FIX / f"{NAME}.statement").read_bytes()
    system = (FIX / f"{NAME}.system").read_bytes()
    trace = (FIX / f"{NAME}.main-transcript").read_bytes()
    keys = (FIX / f"{NAME}.main-keys").read_bytes()
    assert len(proof) == 126828 and len(statement) == 1344 and len(system) == 96
    a, h = proof[1328:59112], proof[59112:126796]
    p = b"".join(map(bstr, [
        b"gordiehowe:aggregation-signed-payment", proof[:32],
        system[:32], system[32:64], statement, system[64:96],
    ]))
    prefixes = [p]
    p += bind(2, 24617, 24197, 463) + bstr(a[464:496])
    prefixes.append(p)
    p += bind(8, 248772, 248219, 619) + bstr(h[1008:1040])
    prefixes.append(p)
    for close_at, field_count, response in [
        (1823, 529, a[6512:6512 + 8464]),
        (10337, 682, h[6800:6800 + 10912]),
    ]:
        assert len(p) == close_at
        p += trace[close_at:close_at + 41] + arr(field_count, response)
        prefixes.append(p)
    assert len(p) == 21299
    phase = (FIX / f"{NAME}.phase-writes").read_bytes()
    p += trace[21299:21340] + phase
    prefixes.append(p)
    offsets = [1563, 1693, 1823, 10337, 21299, 25479]
    for i, (prefix, offset) in enumerate(zip(prefixes, offsets)):
        assert len(prefix) == offset and prefix == trace[:offset]
        assert hashlib.sha256(prefix).digest() == keys[32 * i:32 * (i + 1)]
    assert hashlib.sha256(trace).digest() == proof[-32:]
    print("signed V2 main: statement, roots, H arrays, phase, six keys, and seal match")


if __name__ == "__main__":
    main()
