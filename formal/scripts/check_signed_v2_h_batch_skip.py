#!/usr/bin/env python3
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

"""Compare the source H zerocheck terminal row to a native verifier dump.

Regenerate the optional native dump with GH_DUMP_H_BATCH_ROW=1. The proof
and inherited main prefix are the published deterministic signed seed41
fixture. This checker derives every coefficient from those bytes.
"""

from __future__ import annotations

import hashlib
import sys
from pathlib import Path

from check_signed_v2_gamma import (
    FIX, NAME, PROOF_SHA256, arr, branch_payload, bstr, close, events,
    fs_xof, gf128_mul,
)
from check_signed_v2_view_weights import field_pow, skip_embed

EXPECTED_ROW_SHA = "991f20149ef2d6f296c89fc7cafd01862a5f741e365a37646f8e0e64dbdacd57"


def basis(r: int) -> list[int]:
    points = [skip_embed(i) for i in range(31)]
    if r in points:
        return [int(r == p) for p in points]
    out = []
    for i, p in enumerate(points):
        num = den = 1
        for j, q in enumerate(points):
            if i != j:
                num = gf128_mul(num, r ^ q)
                den = gf128_mul(den, p ^ q)
        out.append(gf128_mul(num, field_pow(den, (1 << 128) - 2)))
    return out


def batch_context() -> tuple[list[int], list[bytes], bytes]:
    proof = (FIX / f"{NAME}.proof").read_bytes()
    assert hashlib.sha256(proof).hexdigest() == PROOF_SHA256
    seed = proof[:32]
    domain = proof[59112:126796]
    m = [int.from_bytes(domain[16*i:16*(i+1)], "little") for i in range(63)]
    prior = (FIX / f"{NAME}.main-transcript").read_bytes()[:25479]
    prior += bstr(branch_payload(1, 0, b"GF(2^128)")) * 2
    prefixes = []
    offset = 0
    for kind, value in events(1, 0):
        if kind == "close":
            prefixes.append(prior)
            prior += close(prior, seed)
        elif kind == "array":
            prior += arr(value, domain[offset:offset+16*value])
            offset += 16*value
        elif kind == "field":
            prior += b"\x01" + domain[offset:offset+16]
            offset += 16
        elif kind == "label":
            prior += bstr(value)
        else:
            raise AssertionError(kind)
    assert offset == 63*16 and len(prefixes) == 26
    return m, prefixes, seed


def source_row() -> tuple[int, list[tuple[int, int]]]:
    m, prefixes, seed = batch_context()

    def draw(index: int, count: int) -> list[int]:
        raw = fs_xof(hashlib.sha256(prefixes[index]).digest(), seed, 16*count)
        return [int.from_bytes(raw[16*i:16*(i+1)], "little") for i in range(count)]

    rho = draw(0, 18)
    l = basis(draw(1, 1)[0])
    s = [draw(2+i, 1)[0] for i in range(18)]
    cross_r = next(x for x in draw(20, 4) if x)
    scales = [field_pow(s[i], d+1) ^ rho[i] for i in range(18) for d in range(2)]
    rhs = 0
    for j in range(15):
        rhs ^= gf128_mul(l[16+j], m[j])
    for k in range(36):
        rhs ^= gf128_mul(scales[k], m[15+k])
    rhs ^= gf128_mul(m[52], m[53]) ^ m[54] ^ gf128_mul(cross_r, m[51])
    terms = ([(1+j, l[16+j]) for j in range(15)] +
             [(16+k, scales[k]) for k in range(36)] +
             [(55, cross_r), (56, gf128_mul(cross_r, cross_r))])
    return rhs, terms


def source_opening() -> tuple[int, int, list[tuple[int, int]]]:
    m, prefixes, seed = batch_context()

    def draw(index: int, count: int) -> list[int]:
        raw = fs_xof(hashlib.sha256(prefixes[index]).digest(), seed, 16*count)
        return [int.from_bytes(raw[16*i:16*(i+1)], "little") for i in range(count)]

    u = draw(21, 3)
    rho = [draw(22+i, 1)[0] for i in range(4)]
    cross_r = next(x for x in draw(20, 4) if x)
    g = field_pow(2, ((1 << 128)-1)//65535)
    inv = lambda x: field_pow(x, (1 << 128)-2)
    known = 0
    terms = []
    for j in range(3):
        known ^= gf128_mul(u[j], m[52+j])
        terms.append((52+j, gf128_mul(u[j], cross_r)))
    cc = 1
    for i in range(4):
        x = rho[i]
        l0 = gf128_mul(gf128_mul(x ^ 1, x ^ g), inv(g))
        l1 = gf128_mul(gf128_mul(x, x ^ g), inv(1 ^ g))
        l2 = gf128_mul(gf128_mul(x, x ^ 1), inv(gf128_mul(g, g ^ 1)))
        known = (gf128_mul(l1, known) ^
                 gf128_mul(l0 ^ l1, m[55+2*i]) ^
                 gf128_mul(l2, m[56+2*i]))
        terms = [(p, gf128_mul(l1, c)) for p, c in terms] + [
            (57+2*i, l0 ^ l1), (58+2*i, l2)]
        cc = gf128_mul(cc, l1)
    assert len(terms) == 11
    return known, cc, terms


def native_row(path: Path) -> tuple[int, list[tuple[int, int]]]:
    data = path.read_bytes()
    rhs = int.from_bytes(data[:16], "little")
    n = int.from_bytes(data[16:24], "little")
    assert len(data) == 24 + 24*n
    terms = [(int.from_bytes(data[24+24*i:32+24*i], "little"),
              int.from_bytes(data[32+24*i:48+24*i], "little")) for i in range(n)]
    return rhs, terms


def main() -> None:
    expected = source_row()
    rhs, terms = expected
    encoding = (rhs.to_bytes(16, "little") + len(terms).to_bytes(8, "little") +
                b"".join(i.to_bytes(8, "little") + c.to_bytes(16, "little")
                         for i, c in terms))
    assert hashlib.sha256(encoding).hexdigest() == EXPECTED_ROW_SHA
    path = Path(sys.argv[1]) if len(sys.argv) > 1 else Path(
        "/private/tmp/gh-signed-h-batch-row.bin")
    if not path.exists():
        print("signed V2 H batch: packet-derived 53-term row digest matches; "
              "native row dump absent")
        return
    actual = native_row(path)
    assert actual[0] == expected[0], (
        f"terminal target: native {actual[0]:032x}, source {expected[0]:032x}")
    assert actual[1] == expected[1], "terminal pad coefficient sequence differs"
    print("signed V2 H batch: target and all 53 terminal pad coefficients match native")
    opening_path = path.with_name("gh-signed-h-batch-opening.bin")
    if opening_path.exists():
        source_known, scale, source_terms = source_opening()
        native_target, native_terms = native_row(opening_path)
        assert native_terms == source_terms, "bit-phase pad coefficient sequence differs"
        native_constant = gf128_mul(native_target ^ source_known,
                                    field_pow(scale, (1 << 128)-2))
        print("signed V2 H bit phase: all 11 pad coefficients match native; "
              f"remaining ViewMap constant={native_constant:032x}")


if __name__ == "__main__":
    main()
