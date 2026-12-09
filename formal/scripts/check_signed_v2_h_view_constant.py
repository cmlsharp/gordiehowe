#!/usr/bin/env python3
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

"""Replay the signed H ViewMap constant through its exported lane DAG."""

from __future__ import annotations

import hashlib
import sys
from pathlib import Path

from check_signed_v2_gamma import FIX, NAME, gf128_mul
from check_signed_v2_view_weights import (
    MASK64, eq_at, packet_dynamic, read_params, rotl,
)
from check_signed_v2_h_batch_skip import source_opening

MAP = Path(__file__).resolve().parents[1] / (
    "GordieHoweCerts/Applications/SignedPayment/HViewData/params.bin.gz")
EXPECTED_CONSTANT = 0x0769025a3ec585afb74add6f4282c7f0
EXPECTED_OPENING_SHA = "27b44119cc6c21e44fae45ea492bc24553f311d043568109a6c4e6930cc2c043"


def read_publics(path: Path) -> list[list[int]]:
    raw = path.read_bytes()
    pos = 0

    def u() -> int:
        nonlocal pos
        x = int.from_bytes(raw[pos:pos+8], "little")
        assert pos + 8 <= len(raw)
        pos += 8
        return x

    out = []
    assert u() == 256
    for _ in range(256):
        n = u()
        bits = raw[pos:pos+n]
        assert len(bits) == n and all(x in (0, 1) for x in bits)
        pos += n
        out.append([sum(int(bit) << j for j, bit in
                        enumerate(bits[64*i:64*(i+1)]))
                    for i in range((n+63)//64)])
    assert pos == len(raw)
    return out


def statement_publics() -> list[list[int]]:
    statement = (FIX / f"{NAME}.statement").read_bytes()
    assert len(statement) == 1344
    pk, ident = statement[:1312], statement[1312:]
    tr = hashlib.shake_256(pk).digest(64)
    out = [[] for _ in range(256)]
    for sp, data in ((1, pk), (13, tr), (14, ident)):
        out[sp] = [sum(((data[8*i+j//8] >> (j%8)) & 1) << j
                       for j in range(64))
                   for i in range(len(data)//8)]
    return out


def replay(publics: list[list[int]]) -> int:
    spaces, _, templates, instances = read_params(MAP)
    lb, s, u, _ = packet_dynamic()
    low = [gf128_mul(eq_at(s[:2], z//16), lb[z%16]) for z in range(64)]
    result = 0
    for inst in instances:
        t = templates[inst.template]
        values = []
        for lanes, start in t.nodes:
            out = []
            for lane in range(lanes):
                v = 0
                for kind, src, rel, rotation, mask in t.terms[start[lane]:start[lane+1]]:
                    x = 0
                    if kind == 0 and rel >= 0 and rel < len(values[src]):
                        x = values[src][rel]
                    elif kind == 1:
                        sp = inst.spaces[src]
                        at = inst.bases[src] + rel
                        if spaces[sp][0] == 1 and 0 <= at < len(publics[sp]):
                            x = publics[sp][at]
                    elif kind == 2 and 0 <= rel < len(inst.constants[src]):
                        x = inst.constants[src][rel]
                    elif kind == 3:
                        x = MASK64
                    v ^= rotl(x, rotation) & mask
                out.append(v)
            values.append(out)
        for j in range(3):
            for lane, x in enumerate(values[t.roots[j]]):
                x = (x << inst.shift) & MASK64
                if not x:
                    continue
                inner = 0
                for z in range(64):
                    if x >> z & 1:
                        inner ^= low[z]
                result ^= gf128_mul(gf128_mul(u[j], eq_at(s[2:], inst.lane0+lane)), inner)
    return result


def main() -> None:
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(
        "/private/tmp/gh-signed-h-batch-publics.bin")
    publics = statement_publics()
    if path.exists():
        assert read_publics(path) == publics, "native public spaces differ from statement"
    result = replay(publics)
    assert result == EXPECTED_CONSTANT, (
        f"ViewMap constant {result:032x} differs from native opening row")
    known, scale, terms = source_opening()
    target = known ^ gf128_mul(scale, result)
    encoding = (target.to_bytes(16, "little") + len(terms).to_bytes(8, "little") +
                b"".join(i.to_bytes(8, "little") + c.to_bytes(16, "little")
                         for i, c in terms))
    assert hashlib.sha256(encoding).hexdigest() == EXPECTED_OPENING_SHA
    print(f"signed V2 H ViewMap constant: {result:032x}, native row matched")


if __name__ == "__main__":
    main()
