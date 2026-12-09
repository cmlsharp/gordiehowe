#!/usr/bin/env python3
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

"""Source-formula probes of the signed H bit ViewMap's word weights.

The static input is `BitViewMap::params()` and the dynamic input is one
native `ViewBitOperands::word_weights` call. Each checked word is evaluated
by injecting its sixteen unit bits into the source lane program, then
pairing the resulting operand bits with the public skip point, operand
combination, and bit-phase equality basis. This is the direct adjoint of
`view_map.h::forward`, independent of the optimized native adjoint path.
"""

from __future__ import annotations

import argparse
import gzip
import hashlib
import struct
from dataclasses import dataclass
from pathlib import Path

from check_signed_v2_gamma import (
    FIX, NAME, PROOF_SHA256, arr, branch_payload, bstr, close, events,
    fs_xof, gf128_mul,
)

MASK64 = (1 << 64) - 1
PARAMS_SHA256 = "fed77d20b5d4126343cfd483d2620bfc4c6986181c95466e9cf0a12e8a5eb818"
INPUTS_SHA256 = "79ed81ddebc7d03f1bf4b07bd9eb8b23380d7d79a9b04beab9f48981fd20905a"
EXPECTED = {
    0: "102f46fcd93880c7530a187cec0abee1",
    1: "256c3ef30aaef8ef207422419ed885d4",
    1000: "2bc0bd2468bd762b44063b802647abc7",
    10000: "2f7646e969be66d70d60f96a44cf581c",
    50000: "7d8b8a2cc3ec8d90284f2882b121e446",
    100000: "b0c367fb182780b16b075083ae949d8a",
    200000: "b48f1b4fcfb1489fc078d2b7e930667f",
    247592: "4c8e5f3e44aef8679e1b1d960383aa70",
}


class Reader:
    def __init__(self, data: bytes):
        self.data = data
        self.off = 0

    def u(self) -> int:
        x = struct.unpack_from("<Q", self.data, self.off)[0]
        self.off += 8
        return x

    def s(self) -> int:
        x = self.u()
        return x if x < 1 << 63 else x - (1 << 64)

    def fields(self) -> list[int]:
        n = self.u()
        out = [int.from_bytes(self.data[self.off + 16*i:self.off + 16*(i+1)], "little")
               for i in range(n)]
        self.off += 16*n
        return out


@dataclass
class Template:
    n: int
    terms: list[tuple[int, int, int, int, int]]
    nodes: list[tuple[int, list[int]]]
    roots: list[int]
    sources: int
    constants: int
    offsets: list[set[tuple[int, int]]]


@dataclass
class Instance:
    template: int
    shift: int
    spaces: list[int]
    bases: list[int]
    lane0: int
    constants: list[list[int]]


def read_params(path: Path):
    data = path.read_bytes()
    if path.suffix == ".gz":
        data = gzip.decompress(data)
    assert hashlib.sha256(data).hexdigest() == PARAMS_SHA256
    r = Reader(data)
    k, width, nspace = r.u(), r.u(), r.u()
    assert (k, width, nspace) == (3, 16, 256)
    spaces = [(r.u(), r.u(), r.u()) for _ in range(nspace)]
    word0 = []
    count = 0
    for kind, _, size in spaces:
        word0.append(count)
        if kind == 0:
            count += (size + 15) // 16
    assert count == 247593
    templates = []
    for _ in range(r.u()):
        n, ni, nt = r.u(), r.u(), r.u()
        terms = [(r.u(), r.u(), r.s(), r.u(), r.u()) for _ in range(nt)]
        nodes = []
        for _ in range(ni):
            lanes = r.u()
            nodes.append((lanes, [r.u() for _ in range(lanes+1)]))
        roots = [r.u() for _ in range(k)]
        sources = max((src for kind, src, _, _, _ in terms if kind == 1), default=-1)+1
        constants = max((src for kind, src, _, _, _ in terms if kind == 2), default=-1)+1
        offsets = [set() for _ in range(sources)]
        for kind, src, lane, rot, mask in terms:
            if kind != 1:
                continue
            for z in range(64):
                if mask >> z & 1:
                    offsets[src].add((lane, ((z - rot) % 64) // 16))
        templates.append(Template(n, terms, nodes, roots, sources, constants, offsets))
    instances = []
    lane0 = 0
    half_open = False
    for _ in range(r.u()):
        ti, shift = r.u(), r.u()
        t = templates[ti]
        source_spaces, bases = [], []
        for _ in range(t.sources):
            source_spaces.append(r.u())
            bases.append(r.s())
        constants = [[r.u() for _ in range(r.u())] for _ in range(t.constants)]
        lanes = (t.n + 63) // 64
        half = lanes == 1 and t.n <= 32
        first = lane0 - 1 if half and half_open else lane0
        instances.append(Instance(ti, shift, source_spaces, bases, first, constants))
        if shift == 0:
            lane0 += lanes
        half_open = half and shift == 0
    assert r.off == len(r.data) and len(instances) == 961 and lane0 == 60600
    return spaces, word0, templates, instances


def read_dynamic(path: Path):
    data = path.read_bytes()
    r = Reader(data)
    lb, s, u, eq = (r.fields() for _ in range(4))
    if r.off == len(data):
        assert hashlib.sha256(data).hexdigest() == INPUTS_SHA256
        alpha = None
    else:
        alpha = r.fields()
    assert r.off == len(r.data)
    assert (len(lb), len(s), len(u), len(eq)) == (16, 18, 3, 16)
    assert alpha is None or len(alpha) == 247593
    return lb, s, u, eq, alpha


def field_pow(x: int, n: int) -> int:
    out = 1
    while n:
        if n & 1:
            out = gf128_mul(out, x)
        x = gf128_mul(x, x)
        n >>= 1
    return out


def skip_embed(i: int) -> int:
    # GF2_128<3>::of_scalar: the bit coordinates against powers of its
    # GF(2^8) generator, in the common polynomial representation.
    h = field_pow(2, ((1 << 128) - 1) // 255)
    out = 0
    for k in range(8):
        if i >> k & 1:
            out ^= field_pow(h, k)
    return out


def skip_basis(r: int) -> list[int]:
    points = [skip_embed(i) for i in range(16)]
    if r in points:
        return [int(r == p) for p in points]
    out = []
    for i, p in enumerate(points):
        numerator = denominator = 1
        for j, q in enumerate(points):
            if i != j:
                numerator = gf128_mul(numerator, r ^ q)
                denominator = gf128_mul(denominator, p ^ q)
        out.append(gf128_mul(numerator, field_pow(denominator, (1 << 128) - 2)))
    return out


def packet_dynamic() -> tuple[list[int], list[int], list[int], list[int]]:
    proof = (FIX / f"{NAME}.proof").read_bytes()
    assert hashlib.sha256(proof).hexdigest() == PROOF_SHA256
    seed = proof[:32]
    domain = proof[59112:126796]
    prior = (FIX / f"{NAME}.main-transcript").read_bytes()[:25479]
    prior += bstr(branch_payload(1, 0, b"GF(2^128)")) * 2
    closes = []
    offset = 0
    for kind, value in events(1, 0):
        if kind == "close":
            closes.append(prior)
            prior += close(prior, seed)
        elif kind == "array":
            count = value
            prior += arr(count, domain[offset:offset+16*count])
            offset += 16*count
        elif kind == "field":
            prior += b"\x01" + domain[offset:offset+16]
            offset += 16
        elif kind == "label":
            prior += bstr(value)
        else:
            raise AssertionError(kind)
    assert offset == 63*16 and len(closes) == 26
    def draw(close_index: int, count: int) -> list[int]:
        raw = fs_xof(hashlib.sha256(closes[close_index]).digest(), seed, 16*count)
        return [int.from_bytes(raw[16*i:16*(i+1)], "little") for i in range(count)]
    r = draw(1, 1)[0]
    s = [draw(2+i, 1)[0] for i in range(18)]
    u = draw(21, 3)
    rho = [draw(22+i, 1)[0] for i in range(4)]
    return skip_basis(r), s, u, [eq_at(rho, b) for b in range(16)]


def rotl(x: int, n: int) -> int:
    return ((x << n) | (x >> (64-n))) & MASK64 if n else x


def eq_at(point: list[int], index: int) -> int:
    out = 1
    for j, x in enumerate(point):
        out = gf128_mul(out, x if index >> j & 1 else 1 ^ x)
    return out


def candidate(inst: Instance, t: Template, q: int, spaces, word0) -> bool:
    for src, offsets in enumerate(t.offsets):
        sp = inst.spaces[src]
        if spaces[sp][0] != 0:
            continue
        base = word0[sp] + inst.bases[src]*4
        if any(base + lane*4 + chunk == q for lane, chunk in offsets):
            return True
    return False


def evaluate_bit(inst: Instance, t: Template, q: int, bit: int, spaces, word0):
    values = []
    for lanes, start in t.nodes:
        out = []
        for lane_index in range(lanes):
            v = 0
            for kind, src, lane, rot, mask in t.terms[start[lane_index]:start[lane_index+1]]:
                if kind == 0:
                    source = values[src][lane]
                elif kind == 1 and spaces[inst.spaces[src]][0] == 0:
                    base = word0[inst.spaces[src]] + inst.bases[src]*4 + lane*4
                    source = 1 << (16*(q-base)+bit) if base <= q < base+4 else 0
                else:
                    source = 0
                v ^= rotl(source, rot) & mask
            out.append(v)
        values.append(out)
    return [values[root] for root in t.roots]


def probe(q: int, spaces, word0, templates, instances, lb, s, u, eq) -> int:
    low = [gf128_mul(eq_at(s[:2], z//16), lb[z%16]) for z in range(64)]
    out = 0
    candidates = [(ins, templates[ins.template]) for ins in instances
                  if candidate(ins, templates[ins.template], q, spaces, word0)]
    for b in range(16):
        per_bit = 0
        for ins, t in candidates:
            roots = evaluate_bit(ins, t, q, b, spaces, word0)
            for j, lanes in enumerate(roots):
                for l, mask in enumerate(lanes):
                    if mask == 0:
                        continue
                    lane_weight = gf128_mul(u[j], eq_at(s[2:], ins.lane0+l))
                    for z in range(64):
                        if mask >> z & 1:
                            per_bit ^= gf128_mul(lane_weight, low[(z+ins.shift)%64])
        out ^= gf128_mul(eq[b], per_bit)
    return out


def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("params", type=Path)
    ap.add_argument("dynamic", type=Path)
    ap.add_argument("word", type=int, nargs="+")
    args = ap.parse_args()
    spaces, word0, templates, instances = read_params(args.params)
    lb, s, u, eq, alpha = read_dynamic(args.dynamic)
    assert (lb, s, u, eq) == packet_dynamic(), "dynamic inputs from proof/statement"
    for q in args.word:
        got = probe(q, spaces, word0, templates, instances, lb, s, u, eq)
        if alpha is not None:
            assert got == alpha[q], f"word {q}: {got:032x} != {alpha[q]:032x}"
        if q in EXPECTED:
            assert got.to_bytes(16, "little").hex() == EXPECTED[q]
        print(f"word {q}: {got.to_bytes(16, 'little').hex()}")


if __name__ == "__main__":
    main()
