#!/usr/bin/env python3
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

"""Check the signed V2 root's fixed trace-dual constants in Lean source."""

from pathlib import Path
import re


SOURCE = (
    Path(__file__).resolve().parents[1]
    / "GordieHoweCerts/Applications/SignedPayment/RootChild.lean"
).read_text()
P = 18446744069414584321
MASK = (1 << 128) - 1


def mul(a: int, b: int) -> int:
    out = 0
    while b:
        if b & 1:
            out ^= a
        carry = a >> 127
        a = (a << 1) & MASK
        if carry:
            a ^= 0x87  # X^128 + X^7 + X^2 + X + 1
        b >>= 1
    return out


def phi16(x: int) -> int:
    for _ in range(16):
        x = mul(x, x)
    return x


def trace(x: int) -> int:
    out = 0
    for _ in range(8):
        out ^= x
        x = phi16(x)
    return out


def power(x: int, n: int) -> int:
    out = 1
    while n:
        if n & 1:
            out = mul(out, x)
        x = mul(x, x)
        n >>= 1
    return out


def trace_bits(x: int) -> int:
    out = 0
    for _ in range(16):
        out ^= x
        x = mul(x, x)
    return out


def main() -> None:
    a = re.search(r"def aDual :.*?\n\s*!\[(.*?)\]", SOURCE, re.S)
    assert a is not None
    coords = re.findall(r"aElt (\d+) (\d+)", a.group(1))
    assert len(coords) == 2
    assert int(coords[0][0]) * 2 % P == 1
    assert int(coords[0][1]) == 0
    assert int(coords[1][0]) == 0
    assert int(coords[1][1]) * 14 % P == 1

    h = re.search(r"def hDual :.*?\n\s*!\[(.*?)\]", SOURCE, re.S)
    assert h is not None
    dual = [int(x, 16) for x in re.findall(r"hElt 0x([0-9a-f]+)", h.group(1))]
    assert len(dual) == 8
    for i in range(8):
        for j in range(8):
            assert trace(mul(1 << i, dual[j])) == int(i == j), (i, j)

    generator = re.search(r"def hBitGenerator .*? hElt 0x([0-9a-f]+)", SOURCE)
    assert generator is not None
    g = int(generator.group(1), 16)
    assert g == power(2, ((1 << 128) - 1) // ((1 << 16) - 1))
    bit = re.search(r"def hBitDual :.*?\n\s*!\[(.*?)\]", SOURCE, re.S)
    assert bit is not None
    bit_dual = [int(x, 16) for x in re.findall(r"hElt 0x([0-9a-f]+)", bit.group(1))]
    assert len(bit_dual) == 16
    for i in range(16):
        for j in range(16):
            assert trace_bits(mul(power(g, i), bit_dual[j])) == int(i == j), (i, j)
    print("signed V2 root and bit-phase dual bases satisfy trace orthogonality")


if __name__ == "__main__":
    main()
