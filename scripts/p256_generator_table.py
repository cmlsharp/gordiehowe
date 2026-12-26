#!/usr/bin/env python3
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0
"""Writes lib/gordiehowe/examples/p256/p256_generator_table.h: the fixed-base
table of the P-256 generator G as constants. From the repository root:

  python3 scripts/p256_generator_table.py > \\
      lib/gordiehowe/examples/p256/p256_generator_table.h

Point 16 j + k is (k + 2) 16^j G for j < 64, k < 16, and the last is
K = -2 M G with M = sum_j 16^j: what host::fb_table computes at the base G,
which the test MdocSignatures.GeneratorTableEqualsComputed compares entry by
entry. A row is x then y, each its Montgomery form (times 2^256 mod p) in four
64-bit limbs, least significant first. The curve's constants are SEC 2's secp256r1."""

P = 2**256 - 2**224 + 2**192 + 2**96 - 1
G = (
    0x6B17D1F2E12C4247F8BCE6E563A440F277037D812DEB33A0F4A13945D898C296,
    0x4FE342E2FE1A7F9B8EE7EB4A7C0F9E162BCE33576B315ECECBB6406837BF51F5,
)
WINDOWS = 64


def add(a, b):
    """a + b for affine points, neither the point at infinity nor its sum."""
    if a == b:
        lam = 3 * (a[0] * a[0] - 1) * pow(2 * a[1], -1, P)
    else:
        assert a[0] != b[0]
        lam = (b[1] - a[1]) * pow(b[0] - a[0], -1, P)
    x = (lam * lam - a[0] - b[0]) % P
    return x, (lam * (a[0] - x) - a[1]) % P


def table():
    points, total, base = [], None, G
    for _ in range(WINDOWS):
        e = add(base, base)
        # the window's first entry is 2 16^j G
        total = e if total is None else add(total, e)
        for _ in range(16):
            points.append(e)
            e = add(e, base)
        for _ in range(4):
            base = add(base, base)
    points.append((total[0], P - total[1]))
    return points


def limbs(v):
    v = (v << 256) % P
    return ", ".join(f"0x{v >> (64 * i) & (2**64 - 1):016x}" for i in range(4))


HEADER = """\
// Copyright 2026 Chad Sharp and Paul Grubbs
// SPDX-License-Identifier: Apache-2.0

// Written by scripts/p256_generator_table.py, which states the layout; do
// not edit. The fixed-base table of the P-256 generator: 1024 points and the
// offset K, each x then y in Montgomery form, four limbs per coordinate.

#ifndef PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_P256_P256_GENERATOR_TABLE_H_
#define PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_P256_P256_GENERATOR_TABLE_H_

#include <array>
#include <cstdint>

namespace proofs::gordiehowe::examples::mdoc::p256_ecdsa::host {

// clang-format off
inline constexpr std::array<std::array<uint64_t, 8>, %d> kGeneratorRows = {{"""

FOOTER = """\
}};
// clang-format on

}  // namespace proofs::gordiehowe::examples::mdoc::p256_ecdsa::host

#endif  // PRIVACY_PROOFS_ZK_LIB_GORDIEHOWE_EXAMPLES_P256_P256_GENERATOR_TABLE_H_"""

if __name__ == "__main__":
    points = table()
    print(HEADER % len(points))
    for x, y in points:
        print(f"    {{{limbs(x)},\n     {limbs(y)}}},")
    print(FOOTER)
