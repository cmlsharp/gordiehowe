#!/usr/bin/env python3
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

"""Check the seven H affine terms against the native compiled description."""

from __future__ import annotations

import gzip
import hashlib
import struct
import sys
from pathlib import Path

DEFAULT = Path(__file__).resolve().parents[1] / (
    "GordieHoweCerts/Applications/SignedPayment/HViewData/affine-ops.bin.gz"
)
RAW_SHA = "bcf2ae009282f07870b791137d5fe3cecd0b8701db4ba1a405c843213078273a"
UNIT = 54969562866131847669016652494142573320
ORIGIN = [1, 122753392676920971658749122761936853580,
          185726315739164108859399796142663757480,
          242075443675499227109267320400911498989,
          222542784214874944227167260511584909351,
          112425233274138136655968706803108112542]


class Reader:
    def __init__(self, raw: bytes):
        self.raw = raw
        self.pos = 0

    def take(self, n: int) -> bytes:
        x = self.raw[self.pos:self.pos+n]
        assert len(x) == n
        self.pos += n
        return x

    def u(self) -> int:
        return int.from_bytes(self.take(8), "little")

    def text(self) -> str:
        return self.take(self.u()).decode()

    def op(self):
        name = self.text()
        rows, cols = self.u(), self.u()
        params = self.take(self.u())
        deps = [self.u() for _ in range(self.u())]
        assert not deps
        return name, rows, cols, params

    def term(self):
        scale = int.from_bytes(self.take(16), "little")
        node, kind, at, count = (self.u() for _ in range(4))
        ops = [self.op() for _ in range(self.u())]
        constants = [int.from_bytes(self.take(16), "little") for _ in range(count)] \
            if kind == 3 else []
        return scale, node, kind, at, count, ops, constants


def params_u64(p: bytes) -> list[int]:
    assert len(p) % 8 == 0
    return list(struct.unpack("<" + "Q"*(len(p)//8), p))


def main() -> None:
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else DEFAULT
    raw = gzip.decompress(path.read_bytes()) if path.suffix == ".gz" else path.read_bytes()
    assert len(raw) == 9452 and hashlib.sha256(raw).hexdigest() == RAW_SHA
    r = Reader(raw)
    assert r.u() == 3
    rows = []
    for _ in range(3):
        name, n, nt = r.text(), r.u(), r.u()
        rows.append((name, n, [r.term() for _ in range(nt)]))
    assert r.pos == len(raw)

    name, n, terms = rows[0]
    assert (name, n, len(terms)) == ("payment.id", 256, 2)
    scale, _, kind, at, count, ops, _ = terms[0]
    assert (scale, kind, at, count) == (1, 0, 617, 256)
    opname, nout, nin, params = ops[0]
    assert (opname, nout, nin) == ("gather", 256, 256)
    assert params_u64(params) == [256, 256] + [
        32*(i//32) + 8*(3-(i%32)//8) + i%8 for i in range(256)]
    assert terms[1][:5] == (1, 1, 1, 0, 256)

    name, n, terms = rows[1]
    assert (name, n, len(terms)) == ("h2c.sample.mem.unit", 39, 3)
    assert terms[0][:5] == (1, 543, 0, 248127, 39)
    assert terms[1][:5] == (UNIT, 528, 0, 7017, 1088)
    assert params_u64(terms[1][5][0][3]) == [1088, 39] + list(range(39))
    assert terms[2][:5] == (1, (1 << 64)-1, 3, 0, 39)
    assert terms[2][6] == [1]*39

    name, n, terms = rows[2]
    assert (name, n, len(terms)) == ("h2c.sample.mem.origin", 39, 2)
    assert terms[0][:5] == (1, 544, 0, 248166, 39)
    assert terms[1][:5] == (1, 540, 0, 77321, 234)
    gather, diagonal, batched = terms[1][5]
    assert gather[:3] == ("gather", 234, 234)
    assert params_u64(gather[3]) == [234, 234] + list(range(234))
    assert diagonal[:3] == ("const_diagonal", 234, 234)
    assert int.from_bytes(diagonal[3][:8], "little") == 234
    diag = [int.from_bytes(diagonal[3][8+16*i:8+16*(i+1)], "little")
            for i in range(234)]
    assert diag == ORIGIN * 39
    assert batched[:3] == ("batched", 39, 234)
    assert batched[3] == (39).to_bytes(8, "little") + (3).to_bytes(8, "little") + \
        b"sum" + (8).to_bytes(8, "little") + (6).to_bytes(8, "little")
    print("signed V2 H affine: all seven native compiled terms match source formulas")


if __name__ == "__main__":
    main()
