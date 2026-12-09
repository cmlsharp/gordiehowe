#!/usr/bin/env python3
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

"""Check every native TreeLayout::group_at entry against the Lean five-run route."""

from __future__ import annotations

import gzip
import hashlib
import struct
import sys
from pathlib import Path

RAW_SHA = "e4416144833380b130b9be6deb023edd2f1af956b8260411d8a541e6008597ed"
DEFAULT = Path(__file__).resolve().parents[1] / (
    "GordieHoweCerts/Applications/SignedPayment/HViewData/bit-groups.bin.gz"
)


def group_at(g: int) -> tuple[int, int]:
    if g < 400:
        return 300638 + g, 1
    if g < 468:
        return 322538 + g - 400, 1
    if g < 536:
        return 324938 + g - 468, 1
    if g < 635:
        return 325038 + g - 536, 1
    return 77561 + g - 635, 0


def main() -> None:
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT
    raw = gzip.decompress(path.read_bytes()) if path.suffix == ".gz" else path.read_bytes()
    assert hashlib.sha256(raw).hexdigest() == RAW_SHA
    (count,) = struct.unpack_from("<Q", raw)
    assert count == 4809 and len(raw) == 8 + 16 * count + 8
    (views,) = struct.unpack_from("<Q", raw, 8 + 16 * count)
    assert views == 0
    for g in range(count):
        assert struct.unpack_from("<QQ", raw, 8 + 16 * g) == group_at(g), g
    assert len({group_at(g)[0] for g in range(count)}) == count
    print("signed V2 H bit stage: all 4809 native group positions and aliases match")


if __name__ == "__main__":
    main()
