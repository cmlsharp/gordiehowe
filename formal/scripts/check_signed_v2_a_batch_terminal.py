#!/usr/bin/env python3
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

"""Recompute the signed A Boolean terminal row from the physical proof."""

from __future__ import annotations

import hashlib
import sys
from pathlib import Path

from check_signed_v2_gamma import (
    FIX, NAME, PROOF_SHA256, arr, branch_payload, bstr, close, events, fs_xof,
)

P = 18446744069414584321
EXPECTED_ROW_SHA = "326956f511fcee6b7cb075d2bb67dbecc73d9b7b810d069a22667d983aa19c3a"
EXPECTED_OPENING_SHA = "943f3d8cd06c9793eb41ec66695f4999d950585b0463f2a045633b3d0bcd9361"
EXPECTED_DENSE_SHA = "8448ac324f14fc393fa462f4282424b9fdb5782909ce455084643bbc660303ec"
F = tuple[int, int]
ZERO = (0, 0)
ONE = (1, 0)


def add(x: F, y: F) -> F:
    return ((x[0] + y[0]) % P, (x[1] + y[1]) % P)


def neg(x: F) -> F:
    return ((-x[0]) % P, (-x[1]) % P)


def sub(x: F, y: F) -> F:
    return add(x, neg(y))


def mul(x: F, y: F) -> F:
    return ((x[0]*y[0] + 7*x[1]*y[1]) % P,
            (x[0]*y[1] + x[1]*y[0]) % P)


def inv(x: F) -> F:
    d = (x[0]*x[0] - 7*x[1]*x[1]) % P
    q = pow(d, P-2, P)
    return (x[0]*q % P, -x[1]*q % P)


def decode(raw: bytes) -> F:
    assert len(raw) == 16
    a, b = int.from_bytes(raw[:8], "little"), int.from_bytes(raw[8:], "little")
    assert a < P and b < P, "noncanonical Goldilocks^2 element"
    return (a, b)


def encode(x: F) -> bytes:
    return x[0].to_bytes(8, "little") + x[1].to_bytes(8, "little")


def draw(prefix: bytes, seed: bytes, count: int) -> list[F]:
    stream = fs_xof(hashlib.sha256(prefix).digest(), seed, 1024)
    at, out = 0, []
    while len(out) < count:
        assert at + 16 <= len(stream)
        a = int.from_bytes(stream[at:at+8], "little")
        b = int.from_bytes(stream[at+8:at+16], "little")
        at += 16
        if a < P and b < P:
            out.append((a, b))
    return out


def basis(r: F) -> list[F]:
    points = [(i, 0) for i in range(7)]
    if r in points:
        return [ONE if r == x else ZERO for x in points]
    result = []
    for i, p in enumerate(points):
        num, den = ONE, ONE
        for j, q in enumerate(points):
            if i != j:
                num = mul(num, sub(r, q))
                den = mul(den, sub(p, q))
        result.append(mul(num, inv(den)))
    return result


def instance_basis(r: F) -> list[F]:
    points = [(i, 0) for i in range(4)]
    if r in points:
        return [ONE if r == x else ZERO for x in points]
    result = []
    for i, p in enumerate(points):
        num, den = ONE, ONE
        for j, q in enumerate(points):
            if i != j:
                num = mul(num, sub(r, q))
                den = mul(den, sub(p, q))
        result.append(mul(num, inv(den)))
    return result


def context() -> tuple[list[F], list[bytes], bytes]:
    proof = (FIX / f"{NAME}.proof").read_bytes()
    assert hashlib.sha256(proof).hexdigest() == PROOF_SHA256
    seed, domain = proof[:32], proof[1328:59112]
    m = [decode(domain[16*i:16*(i+1)]) for i in range(29)]
    main = (FIX / f"{NAME}.main-transcript").read_bytes()[:25479]
    prefix = main + bstr(branch_payload(0, 0, b"Goldilocks^2"))*2
    prefixes, offset = [], 0
    for kind, value in events(0, 0):
        if kind == "close":
            prefixes.append(prefix)
            prefix += close(prefix, seed)
        elif kind == "array":
            prefix += arr(value, domain[offset:offset+16*value])
            offset += 16*value
        elif kind == "field":
            prefix += b"\x01" + domain[offset:offset+16]
            offset += 16
        else:
            raise AssertionError(kind)
    assert offset == 29*16 and len(prefixes) == 16
    return m, prefixes, seed


def source_row() -> tuple[F, list[tuple[int, F]]]:
    m, prefixes, seed = context()
    rho = draw(prefixes[0], seed, 12)
    skip = draw(prefixes[1], seed, 1)[0]
    rounds = [draw(prefixes[2+i], seed, 1)[0] for i in range(12)]
    cross = next(x for x in draw(prefixes[14], seed, 3) if x != ZERO)
    l = basis(skip)
    scale = [sub(mul(rounds[i], rounds[i]) if d else rounds[i], rho[i])
             for i in range(12) for d in range(2)]
    known = ZERO
    for j in range(3):
        known = add(known, mul(l[4+j], m[j]))
    for k in range(24):
        known = add(known, mul(scale[k], m[3+k]))
    rhs = sub(sub(sub(mul(m[28], m[28]), m[28]), mul(cross, m[27])), known)
    terms = ([(j, neg(l[4+j])) for j in range(3)] +
             [(3+k, neg(scale[k])) for k in range(24)] +
             [(28, cross), (29, mul(cross, cross))])
    return rhs, terms


def native_row(path: Path) -> tuple[F, list[tuple[int, F]]]:
    raw = path.read_bytes()
    rhs = decode(raw[:16])
    n = int.from_bytes(raw[16:24], "little")
    assert len(raw) == 24 + 24*n
    return rhs, [(int.from_bytes(raw[24+24*i:32+24*i], "little"),
                  decode(raw[32+24*i:48+24*i])) for i in range(n)]


def source_opening() -> tuple[F, list[tuple[int, F]]]:
    m, prefixes, seed = context()
    u = draw(prefixes[15], seed, 1)[0]
    cross = next(x for x in draw(prefixes[14], seed, 3) if x != ZERO)
    return mul(u, m[28]), [(27, mul(u, cross))]


def source_dense() -> bytes:
    _, prefixes, seed = context()
    rounds = [draw(prefixes[2+i], seed, 1)[0] for i in range(12)]
    skip = draw(prefixes[1], seed, 1)[0]
    scalar = draw(prefixes[15], seed, 1)[0]
    lb = instance_basis(skip)
    out = bytearray()
    for t in range(8704):
        eq = ONE
        for j, x in enumerate(rounds):
            eq = mul(eq, x if (t // 4) >> j & 1 else sub(ONE, x))
        out.extend(encode(mul(mul(scalar, eq), lb[t % 4])))
    return bytes(out)


def main() -> None:
    rhs, terms = source_row()
    assert len(terms) == 29
    encoding = (encode(rhs) + len(terms).to_bytes(8, "little") +
                b"".join(i.to_bytes(8, "little") + encode(c) for i, c in terms))
    assert hashlib.sha256(encoding).hexdigest() == EXPECTED_ROW_SHA
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(
        "/private/tmp/gh-signed-a-batch-terminal.bin")
    if path.exists():
        assert native_row(path) == (rhs, terms), "native A Boolean terminal row differs"
        print("signed A Boolean terminal: target and all 29 terms match native")
    opening_rhs, opening_terms = source_opening()
    opening = (encode(opening_rhs) + len(opening_terms).to_bytes(8, "little") +
               b"".join(i.to_bytes(8, "little") + encode(c)
                        for i, c in opening_terms))
    assert hashlib.sha256(opening).hexdigest() == EXPECTED_OPENING_SHA
    opening_path = path.with_name("gh-signed-a-batch-opening.bin")
    if opening_path.exists():
        assert native_row(opening_path) == (opening_rhs, opening_terms), (
            "native A Boolean opening row differs")
        print("signed A Boolean opening: target and operand pad match native")
    dense = source_dense()
    assert hashlib.sha256(dense).hexdigest() == EXPECTED_DENSE_SHA
    dense_path = path.with_name("gh-signed-a-batch-form.bin")
    if dense_path.exists():
        assert dense_path.read_bytes() == dense, "native A dense opening differs"
        print("signed A Boolean opening: all 8,704 dense coefficients match native")


if __name__ == "__main__":
    main()
