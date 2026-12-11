#!/usr/bin/env python3
"""Differential check of the native signed H private leaf's 112 corner rows.

The arithmetic mirrors the executable polynomial bases in GF2_128.lean and
GF2_256.lean. The corresponding typed row implications are kernel checked in
V2SignedPrivateCorners.lean. No captured row coefficient is an oracle here.
"""

import argparse
import gzip
from pathlib import Path

ROOT = 0x3EB106695B05C8ABD55C2988283D9F1DA69BDB254DA449172672838721AEFB


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def mul(a: int, b: int, width: int, reduction: int) -> int:
    mask = (1 << width) - 1
    out = 0
    for _ in range(width):
        if b & 1:
            out ^= a
        b >>= 1
        carry = a >> (width - 1)
        a = ((a << 1) & mask) ^ (reduction if carry else 0)
    return out


def mul128(a: int, b: int) -> int:
    return mul(a, b, 128, 0x87)


def mul256(a: int, b: int) -> int:
    return mul(a, b, 256, 0x425)


def power256(a: int, n: int) -> int:
    out = 1
    while n:
        if n & 1:
            out = mul256(out, a)
        a = mul256(a, a)
        n >>= 1
    return out


def embed(a: int, powers: list[int]) -> int:
    out = 0
    for i in range(128):
        if (a >> i) & 1:
            out ^= powers[i]
    return out


def read(path: Path) -> tuple[list[str], list[list[str]]]:
    if path.suffix == ".gz":
        with gzip.open(path, "rt", encoding="ascii") as source:
            lines = source.read().splitlines()
    else:
        lines = path.read_text(encoding="ascii").splitlines()
    require(len(lines) == 176, f"expected 176 lines, got {len(lines)}")
    require(lines[0] == "GH_PRIVATE_LEAF_ROWS_V1", "wrong trace marker")
    return lines, [line.split() for line in lines]


def tagged(parts: list[list[str]], index: int, name: str) -> list[str]:
    require(bool(parts[index]) and parts[index][0] == name,
            f"line {index}: expected {name}")
    return parts[index][1:]


def field_hex(value: str, width: int) -> int:
    require(len(value) == 2 * width, f"expected {width}-byte field hex")
    return int.from_bytes(bytes.fromhex(value), "little")


def check(path: Path, mutate: bool, strict_seed41: bool = False) -> list[list[str]]:
    _, parts = read(path)
    leaf = list(map(int, tagged(parts, 1, "leaf")))
    require(len(leaf) == 5 and min(leaf) >= 0 and leaf[1] < 34 and leaf[3] % 512 == 0,
            "invalid lane, query or nonce bit position")
    if strict_seed41:
        require(leaf == [0, 0, 87608, 0, 622], "wrong signed fixture leaf geometry")
    slots = list(map(int, tagged(parts, 2, "slots")))
    nonce = list(map(int, tagged(parts, 3, "nonce_cells")))
    base = [field_hex(x, 16) for x in tagged(parts, 4, "base")]
    coeff = [field_hex(x, 16) for x in tagged(parts, 5, "r_coeff")]
    beta = [field_hex(x, 16) for x in tagged(parts, 6, "beta")]
    sources = []
    for i in range(54):
        line = tagged(parts, 7 + i, "S")
        require(len(line) == 5 and int(line[0]) == i, f"source {i}: malformed line")
        sources.append(tuple(map(int, line[1:])))
    affine_rows = list(map(int, tagged(parts, 61, "affine_rows")))
    word_rows = list(map(int, tagged(parts, 62, "word_rows")))
    canonical_rows = list(map(int, tagged(parts, 63, "canonical_rows")))
    require(len(slots) == 56 and len(nonce) == 512, "wrong slot counts")
    require(len(base) == 2 and len(coeff) == 54 and len(beta) == 55,
            "wrong coefficient counts")
    require(nonce == [leaf[3] + i for i in range(512)], "wrong nonce cell order")
    row_base = (leaf[3] // 512) * 784502
    require(affine_rows == [row_base, row_base + 1],
            "wrong affine row IDs")
    require(word_rows == [affine_rows[0] + 2 + 129 * i for i in range(56)],
            "wrong word row IDs")
    require(canonical_rows == [affine_rows[0] + 784448 + i for i in range(54)],
            "wrong canonical row IDs")
    if strict_seed41:
        require(affine_rows[0] == 0, "wrong signed fixture first row")
    require(all(slots[i + 2] == sources[i][2] + 1 for i in range(54)),
            "source/slot mismatch")
    require(all(short in (0, 1) for _, short, _, _ in sources), "invalid short flag")

    powers = [1]
    for _ in range(127):
        powers.append(mul256(powers[-1], ROOT))
    delta = [power256(x, 1 << 16) ^ x for x in powers]
    placeholder = [0 if short else 2 for _, short, _, _ in sources]

    def weighted(weights: list[int]) -> int:
        out = 0
        for a, word in zip(weights, placeholder):
            out ^= mul128(a, word)
        return out

    def nonzero(corners: list[tuple[int, int, int]]) -> list[tuple[int, int, int]]:
        return [corner for corner in corners if corner[2]]

    r = nonzero([(slots[i + 2], 0, embed(coeff[i], powers)) for i in range(54)]
                + [(0, 0, embed(base[0] ^ weighted(coeff), powers)), (slots[1], 0, 1)])
    f = nonzero([(slots[i + 2], 0, embed(beta[i + 1], powers)) for i in range(54)]
                + [(0, 0, embed(base[1] ^ mul128(beta[0], base[0])
                                  ^ weighted(beta[1:]), powers)),
                   (slots[1], 0, embed(beta[0], powers)), (slots[0], 0, 1)])
    expected: list[tuple[int, list[tuple[int, int, int]]]] = [
        (affine_rows[0], r), (affine_rows[1], f)]
    for i in range(56):
        expected.append((word_rows[i], [(slots[i], 0, 1)] +
                         [(leaf[4] + 1 + 128 * i + b, 0, powers[b]) for b in range(128)]))
    for i, (_, short, _, inverse) in enumerate(sources):
        corners = [] if short else [(0, 0, 1)]
        corners += nonzero([(leaf[4] + 1 + 128 * (i + 2) + b,
                             0 if short else inverse + 1, delta[b]) for b in range(128)])
        expected.append((canonical_rows[i], corners))

    for i, (row, corners) in enumerate(expected):
        line = tagged(parts, 64 + i, "R")
        require(len(line) >= 2, f"row {i}: short header")
        actual_row, actual_count = map(int, line[:2])
        require(len(line) == 2 + 3 * actual_count,
                f"row {i}: expected {actual_count} corners")
        actual = [(int(line[2 + 3 * j]), int(line[3 + 3 * j]),
                   field_hex(line[4 + 3 * j], 32))
                  for j in range(actual_count)]
        if mutate and i == 0:
            left, right, value = actual[0]
            actual[0] = (left, right, value ^ 1)
        require((actual_row, actual) == (row, corners), f"row {i} mismatch")
    print(f"checked 112 native compact H leaf rows and 512 nonce slots for wallet {leaf[0]}, query {leaf[1]}")
    return parts


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trace", type=Path)
    parser.add_argument("--mutate-first-coeff", action="store_true")
    parser.add_argument("--strict-seed41", action="store_true",
                        help="also require the saved first-leaf absolute geometry")
    args = parser.parse_args()
    try:
        check(args.trace, args.mutate_first_coeff, args.strict_seed41)
    except (ValueError, IndexError) as error:
        parser.exit(1, f"private leaf trace rejected: {error}\n")
