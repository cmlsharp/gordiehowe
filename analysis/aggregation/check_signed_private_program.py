#!/usr/bin/env python3
"""Check every private column of a pinned signed-wallet circuit in native wallet order."""

import argparse
from hashlib import sha256
from pathlib import Path
import struct

import check_signed_private_leaf_rows as leaf
from signed_private_envelope import wallet_disclosures


U32 = struct.Struct("<I")
U64 = struct.Struct("<Q")
CORNER = struct.Struct("<QQQ32s")
ONE = (1).to_bytes(32, "little")
COMPACT_TAG = b"GH-aggregate-compact-switch/1"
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


def packed_schedule(source):
    depth = word(source)
    leaf.require(2 <= depth <= 17, "invalid compact switch depth")
    rows, grids = [], []
    for i in range(depth):
        k, n, height = word(source), word(source), word(source)
        leaf.require(0 < k <= n//2 and 16 <= n <= 2**32 and n & (n-1) == 0, "invalid compact RS grid")
        leaf.require(height in (4, 8, 16, 32, 64, 128), "invalid compact row count")
        if i:
            leaf.require(k == (grids[-1][0]+height-1)//height, "wrong compact child dimension")
        grids.append((k, n))
        rows.append(height)
    leaf.require(rows[-1] == 16, "invalid terminal layout")
    return grids, rows


def bit_layout(source, bits):
    leaf.require(word(source) == bits, "unexpected zero-pad slot")
    leaf.require(word(source) == bits, "unexpected number of packet bits")
    leaf.require(all(word(source) == index for index in range(bits)), "wrong nonce bit slots")
    leaf.require(word(source) == 0, "unexpected public maps")


def public_columns(packet, variable, packed=False):
    supported = (0x19, 0x1a, 0x1b, 0x1c, 0x1d) if variable else (2,)
    if packed:
        supported = (0x82,)
    leaf.require(len(packet) >= 20 and packet[:7] == b"GHSWAGG" and
                 (packet[7] & ~0x40) in supported, "wrong aggregate policy")
    lanes, hidden, terminal = struct.unpack_from("<3I", packet, 8)
    leaf.require(terminal >= 16, "invalid terminal cap")
    wallets = list(wallet_disclosures(packet, lanes, hidden))
    prefix = wallets[-1].end
    leaf.require(prefix + 4 <= len(packet), "truncated outer length")
    outer_bytes = U32.unpack_from(packet, prefix)[0]
    leaf.require(prefix + 4 + outer_bytes == len(packet), "wrong outer length")
    return hidden, wallets


def coefficient_rows(parts):
    result = {}
    for fields in parts[64:]:
        row, count = map(int, fields[1:3])
        corners = [(int(fields[k]), int(fields[k + 1]), bytes.fromhex(fields[k + 2]))
                   for k in range(3, len(fields), 3)]
        leaf.require(len(corners) == count and row not in result, "invalid fixture corner list")
        result[row] = corners
    return result


def check_column(source, remaining, trace_path, parts, claimed, bits):
    first_word = int(parts[1][-1])
    nonces = list(map(int, leaf.tagged(parts, 3, "nonce_cells")))
    affine_rows = list(map(int, leaf.tagged(parts, 61, "affine_rows")))
    word_rows = list(map(int, leaf.tagged(parts, 62, "word_rows")))
    canonical_rows = list(map(int, leaf.tagged(parts, 63, "canonical_rows")))
    fixture = coefficient_rows(parts)
    consumed = 0

    def match(row, terms):
        nonlocal consumed
        for left, right, value in terms:
            leaf.require(consumed < remaining, "missing source corner")
            if CORNER.unpack(exact(source, CORNER.size)) != (row, left, right, value):
                raise ValueError(f"row {row}, column corner {consumed} differs from source")
            consumed += 1

    def slot(wire):
        if wire < 2:
            return 0 if wire == 0 else 1 + bits
        if wire < 514:
            return 1 + nonces[wire - 2]
        return 1 + first_word + wire - 514

    for row in affine_rows:
        match(row, fixture[row])
    for i, row in enumerate(word_rows):
        match(row, fixture[row])
        for b in range(128):
            pos = 1 + first_word + 128*i + b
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
            leaf.require(len(fields) == 3 + 2*count, "invalid SHA gate length")
            match(first_gate + gate, ((slot(int(fields[i])), slot(int(fields[i+1])), ONE)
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
    return consumed


def check(program_path, expected_pin, trace_path, packet_path, control_paths):
    packet = packet_path.read_bytes()
    digest = sha256()
    with program_path.open("rb") as source:
        for chunk in iter(lambda: source.read(1 << 20), b""):
            digest.update(chunk)
        leaf.require(digest.hexdigest() == expected_pin.lower(), "program SHA-256 differs from verifier pin")
        source.seek(0)
        variable = source.peek(len(RATE_TAG)).startswith(RATE_TAG)
        packed = source.peek(len(COMPACT_TAG)).startswith(COMPACT_TAG)
        if packed:
            exact(source, len(COMPACT_TAG))
        elif variable:
            exact(source, len(RATE_TAG))
        leaf.require(exact(source, len(PROGRAM_TAG)) == PROGRAM_TAG, "wrong circuit tag")
        leaf.require((word(source), word(source)) == (65536, 186 if packed else 178), "wrong transcript parameters")
        hidden, wallets = public_columns(packet, variable, packed)
        read_grids = packed_schedule if packed else schedule
        columns = len(wallets)*hidden
        leaf.require(len(control_paths) == columns, "supply one row file per selected column in wallet order")
        bits = 512*columns
        read_grids(source)
        leaf.require((word(source), word(source)) == (0, 0), "unexpected odd source rows")
        bit_layout(source, bits)
        read_grids(source)
        equations, corners = word(source), word(source)
        leaf.require(equations == columns*784502, "wrong binary equation count")
        consumed, next_cell = 0, bits + 1
        for index, path in enumerate(control_paths):
            parts = leaf.check(path, False)
            lane, query = divmod(index, hidden)
            wallet = wallets[lane]
            position = list(map(int, leaf.tagged(parts, 1, "leaf")))
            leaf.require(position[:4] == [lane, query, wallet.nonce_start + 64*query, 512*index],
                         "row file identifies the wrong wallet, query or nonce offset")
            for row, (offset, short) in enumerate(wallet.sources[query]):
                addr, flag, value, inverse = map(int, parts[7+row][2:])
                leaf.require((addr, flag, value) == (offset, short, next_cell),
                             "source offset, run flag or value slot differs from wallet layout")
                next_cell += 1
                leaf.require(inverse == (0 if short else next_cell), "wrong inverse slot")
                next_cell += int(not short)
            slots = list(map(int, leaf.tagged(parts, 2, "slots")))
            leaf.require(slots[:2] == [next_cell+2, next_cell+1] and position[4] == next_cell + 2,
                         "wrong reconstructed-word or first bit slot")
            start = wallet.digest_start + 32*query
            consumed += check_column(source, corners-consumed, trace_path, parts, packet[start:start+32], bits)
            next_cell = position[4] + 56*128 + 776966
        leaf.require(consumed == corners, "unexpected trailing corners")
        bit_layout(source, bits)
        leaf.require(not source.read(1), "unexpected program bytes")
    print(f"checked {equations:,} binary source equations, {consumed:,} ordered corners, "
          f"both nonce layouts and the public digest of each selected column against {digest.hexdigest()}")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--program", required=True, type=Path)
    parser.add_argument("--pin", required=True, help="SHA-256 reported by the independent aggregate verifier")
    parser.add_argument("--sha-trace", required=True, type=Path)
    parser.add_argument("--packet", required=True, type=Path)
    parser.add_argument("--controls", type=Path, action="append",
                        help="row export for each hidden column, repeated in wallet and query order")
    args = parser.parse_args()
    try:
        paths = args.controls or [Path(__file__).resolve().parents[1] / "fixtures/signed-v2-seed41.private-leaf-rows.gz"]
        check(args.program, args.pin, args.sha_trace, args.packet, paths)
    except (ValueError, IndexError, OSError, struct.error) as error:
        parser.exit(1, f"private program rejected: {error}\n")
