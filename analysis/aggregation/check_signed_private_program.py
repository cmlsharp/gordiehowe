#!/usr/bin/env python3
"""Compare the full pinned seed-41 aggregate circuit with its native row specifications."""

import argparse
from hashlib import sha256
from pathlib import Path
import struct

import check_signed_private_leaf_rows as leaf


U32 = struct.Struct("<I")
U64 = struct.Struct("<Q")
CORNER = struct.Struct("<QQQ32s")
ONE = (1).to_bytes(32, "little")
RATE_TAG = b"GH-aggregate-radius-queries/1"
PROGRAM_TAG = b"GH-aggregate-quadratics/1"


def exact(source, size):
    data = source.read(size)
    leaf.require(len(data) == size, "truncated program")
    return data


def word(source):
    return U64.unpack(exact(source, 8))[0]


def schedule(source):
    depth = word(source)
    leaf.require(2 <= depth <= 64, "invalid schedule depth")
    grids = [(word(source), word(source)) for _ in range(depth)]
    for k, n in grids:
        leaf.require(0 < k <= n and n & (n - 1) == 0, "invalid RS grid")
    return grids


def bit_layout(source, nonces):
    leaf.require(word(source) == 512, "unexpected zero-pad slot")
    leaf.require(word(source) == len(nonces), "unexpected number of packet bits")
    leaf.require([word(source) for _ in nonces] == nonces, "wrong nonce bit slots")
    leaf.require(word(source) == 0, "unexpected public maps")


def public_digest(packet, short_count, variable):
    supported = (0x19, 0x1a, 0x1b, 0x1c, 0x1d) if variable else (2,)
    leaf.require(len(packet) >= 28 and packet[:7] == b"GHSWAGG" and
                 (packet[7] & ~0x40) in supported, "wrong aggregate policy")
    lanes, hidden, terminal, wallet_bytes, metadata = struct.unpack_from("<5I", packet, 8)
    leaf.require((lanes, hidden, terminal, wallet_bytes) == (1, 1, 4096, 126828),
                 "requires the single-leaf seed-41 wallet")
    omitted = 64 + 2 * short_count + 16 * (54 - short_count)
    at = 28 + metadata + wallet_bytes - omitted
    proof_bytes = U32.unpack_from(packet, at + 32)[0]
    leaf.require(at + 36 + proof_bytes == len(packet), "wrong public digest offset")
    return packet[at:at + 32]


def coefficient_rows(parts):
    result = {}
    for fields in parts[64:]:
        row, count = map(int, fields[1:3])
        corners = [(int(fields[k]), int(fields[k + 1]), bytes.fromhex(fields[k + 2]))
                   for k in range(3, len(fields), 3)]
        leaf.require(len(corners) == count and row not in result, "invalid fixture corner list")
        result[row] = corners
    return result


def check(program_path, expected_pin, trace_path, packet_path, controls_path):
    leaf.check(controls_path, False)
    _, parts = leaf.read(controls_path)
    first_word = int(parts[1][-1])
    nonces = list(map(int, leaf.tagged(parts, 3, "nonce_cells")))
    short_count = sum(int(parts[7 + i][3]) for i in range(54))
    fixture = coefficient_rows(parts)
    word_rows = list(map(int, leaf.tagged(parts, 62, "word_rows")))
    canonical_rows = list(map(int, leaf.tagged(parts, 63, "canonical_rows")))
    packet = packet_path.read_bytes()
    digest = sha256()
    with program_path.open("rb") as source:
        for chunk in iter(lambda: source.read(1 << 20), b""):
            digest.update(chunk)
        leaf.require(digest.hexdigest() == expected_pin.lower(), "program SHA-256 differs from verifier pin")
        source.seek(0)
        variable = source.peek(len(RATE_TAG)).startswith(RATE_TAG)
        if variable:
            exact(source, len(RATE_TAG))
        leaf.require(exact(source, len(PROGRAM_TAG)) == PROGRAM_TAG, "wrong circuit tag")
        leaf.require((word(source), word(source)) == (65536, 178), "wrong transcript parameters")
        claimed = public_digest(packet, short_count, variable)
        schedule(source)
        leaf.require((word(source), word(source)) == (0, 0), "unexpected odd source rows")
        bit_layout(source, nonces)
        schedule(source)
        equations, corner_count = word(source), word(source)
        leaf.require(equations == canonical_rows[-1] + 1, "wrong binary equation count")
        consumed = 0

        def match(row, terms):
            nonlocal consumed
            for left, right, value in terms:
                leaf.require(consumed < corner_count, "missing source corner")
                actual = CORNER.unpack(exact(source, CORNER.size))
                if actual != (row, left, right, value):
                    raise ValueError(f"row {row}, corner {consumed} differs from source")
                consumed += 1

        def slot(wire):
            if wire < 2:
                return 0 if wire == 0 else 513
            if wire < 514:
                return 1 + nonces[wire - 2]
            return 1 + first_word + wire - 514

        match(0, fixture[0])
        match(1, fixture[1])
        for i, row in enumerate(word_rows):
            match(row, fixture[row])
            for b in range(128):
                pos = 1 + first_word + 128 * i + b
                match(row + 1 + b, [(pos, pos, ONE), (pos, 0, ONE)])
        first_gate = word_rows[-1] + 129
        with trace_path.open("rt", encoding="ascii") as trace:
            header = [trace.readline().split() for _ in range(9)]
            leaf.require(header[:4] == [["GH_NATIVE_SHA_LEAF_V1"], ["base", "7682"],
                         ["gates", "776966"], ["rows", "776966"]], "unexpected native SHA shape")
            leaf.require(header[8][:1] == ["wires"] and len(header[8]) == 257, "missing SHA digest addresses")
            outputs = list(map(int, header[8][1:]))
            gates = int(header[2][1])
            for gate in range(gates):
                fields = trace.readline().split()
                leaf.require(len(fields) >= 3 and fields[:2] == ["R", str(gate)], "wrong native gate index")
                count = int(fields[2])
                leaf.require(len(fields) == 3 + 2 * count, "invalid SHA gate length")
                match(first_gate + gate, ((slot(int(fields[i])), slot(int(fields[i + 1])), ONE)
                                          for i in range(3, len(fields), 2)))
            leaf.require(not trace.read(1), "unexpected SHA rows")
        first_pin = first_gate + gates
        for bit, output in enumerate(outputs):
            row = first_pin + bit
            match(row, [(slot(output), 0, ONE)])
            if claimed[bit // 8] >> (bit % 8) & 1:
                match(row, [(0, 0, ONE)])
        leaf.require(first_pin + 256 == canonical_rows[0], "wrong canonical-row offset")
        for row in canonical_rows:
            match(row, fixture[row])
        leaf.require(consumed == corner_count, "unexpected trailing corners")
        bit_layout(source, nonces)
        leaf.require(not source.read(1), "unexpected program bytes")
    print(f"checked {equations:,} binary source equations, {consumed:,} ordered corners, "
          f"both nonce layouts and the 32-byte claimed digest against {digest.hexdigest()}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--program", required=True, type=Path)
    parser.add_argument("--pin", required=True, help="SHA-256 reported by the independent aggregate verifier")
    parser.add_argument("--sha-trace", required=True, type=Path)
    parser.add_argument("--packet", required=True, type=Path)
    parser.add_argument("--controls", type=Path, default=Path(__file__).resolve().parents[1] /
                        "fixtures/signed-v2-seed41.private-leaf-rows.gz")
    args = parser.parse_args()
    try:
        check(args.program, args.pin, args.sha_trace, args.packet, args.controls)
    except (ValueError, IndexError, OSError, struct.error) as error:
        parser.exit(1, f"private program rejected: {error}\n")
