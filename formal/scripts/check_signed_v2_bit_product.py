#!/usr/bin/env python3
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

"""Compare Lean's fixed H bit basis and product formula with a native trace.

Pass a log from a temporary benchmark build with GH_DUMP_BIT_PRODUCT enabled.
The trace supplies Eq and expected D; the 16 dual constants come from Lean
source. No proof-dependent challenge or coefficient is stored in the repo.
"""

import argparse
from pathlib import Path
import re

MASK = (1 << 128) - 1
SOURCE = (
    Path(__file__).resolve().parents[1]
    / "GordieHoweCerts/Applications/SignedPayment/RootChild.lean"
)


def mul(a: int, b: int) -> int:
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        carry = a >> 127
        a = (a << 1) & MASK
        if carry:
            a ^= 0x87
    return out


def power(a: int, n: int) -> int:
    out = 1
    while n:
        if n & 1:
            out = mul(out, a)
        a = mul(a, a)
        n >>= 1
    return out


def decode(line: str) -> tuple[str, list[int]]:
    prefix, name, joined = line.split()
    assert prefix == "GH_BIT_PRODUCT"
    assert joined.startswith("16") and len(joined) == 2 + 16 * 32
    values = [
        int.from_bytes(bytes.fromhex(joined[2 + 32 * i : 2 + 32 * (i + 1)]), "little")
        for i in range(16)
    ]
    return name, values


def main() -> None:
    parser = argparse.ArgumentParser()
    parser.add_argument("native_log", type=Path)
    args = parser.parse_args()
    lines = [
        line for line in args.native_log.read_text().splitlines()
        if line.startswith("GH_BIT_PRODUCT ")
    ]
    assert len(lines) == 6 and lines[:3] == lines[3:]
    native = dict(map(decode, lines[:3]))
    bit = re.search(r"def hBitDual :.*?\n\s*!\[(.*?)\]", SOURCE.read_text(), re.S)
    assert bit is not None
    dual = [int(x, 16) for x in re.findall(r"hElt 0x([0-9a-f]+)", bit.group(1))]
    assert native["dual"] == dual
    result = []
    for k in range(16):
        weighted = 0
        for b in range(16):
            weighted ^= mul(power(dual[b], 1 << k), native["eq"][b])
        result.append(power(weighted, 1 << ((128 - k) % 128)))
    assert native["d"] == result
    print("signed H bit product: 16 duals and 16 D coefficients match native")


if __name__ == "__main__":
    main()
