#!/usr/bin/env python3
"""Replay the signed-column outer proof and check its terminal RS openings.

The public program supplies both schedules and the GKR sizes. This differential
replays the Fiat–Shamir transcript, field and subset readers, Merkle openings,
and both final codes. The native verifier also checks GKR and the accumulated
sumcheck targets.
"""

import argparse
from dataclasses import dataclass
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from tempfile import TemporaryDirectory
import struct
import sys

from check_signed_private_leaf_rows import require
from check_signed_private_program import CORNER, PROGRAM_TAG, RATE_TAG, exact, schedule, word
from check_switch_terminal import (GOLD, check_terminal, restore_column,
                                   terminal_pivot, terminal_targets, values)
from switch_parameters import radius_queries

REPO = Path(__file__).resolve().parents[2]
sys.path.insert(0, str(REPO / "formal" / "scripts"))
from check_signed_v2_gamma import bstr, fs_xof

U32 = struct.Struct("<I")
U64 = struct.Struct("<Q")


@dataclass
class FieldPlan:
    grids: list[tuple[int, int]]
    equations: int
    bits: int


def program(path, pin, rate, bits):
    with path.open("rb") as f:
        digest = sha256()
        for chunk in iter(lambda: f.read(1 << 20), b""):
            digest.update(chunk)
        require(digest.digest() == pin, "program digest differs from the public pin")
        f.seek(0)
        if rate:
            require(exact(f, len(RATE_TAG)) == RATE_TAG, "expected the variable-query program")
        require(exact(f, len(PROGRAM_TAG)) == PROGRAM_TAG, "unexpected program kind")
        budget, queries = word(f), word(f)
        require((budget, queries) == (65536, 178), "unexpected signed-column profile")
        fields = []
        for _ in range(2):
            grids = schedule(f)
            for k, n in grids:
                require(n == max(16, 1 << ((rate or 8)*k - 1).bit_length()), "wrong grid rate")
            require(all(c == (k+15)//16 for (k, _), (c, _) in zip(grids, grids[1:])),
                    "wrong child dimension")
            equations, corners = word(f), word(f)
            f.seek(CORNER.size * corners, 1)
            word(f)  # The pinned program also identifies the zero-pad slot.
            require(word(f) == bits, "wrong number of reconciled bits")
            f.seek(8*bits, 1)
            require(word(f) == 0, "unexpected additional linear maps")
            fields.append(FieldPlan(grids, equations, bits))
        require(not f.read(1), "trailing program bytes")
    return budget, queries, fields


class Point:
    def __init__(self, key, budget):
        self.key = key
        self.budget = budget
        self.buffer = fs_xof(key, b"", 32)
        self.offset = 0

    def read(self, size):
        end = self.offset + size
        require(end <= self.budget, "challenge stream budget exhausted")
        if end > len(self.buffer):
            size_hint = min(self.budget, max(end, 2 * len(self.buffer)))
            self.buffer = fs_xof(self.key, b"", size_hint)
        data = self.buffer[self.offset:end]
        self.offset = end
        return data

    def fields(self, count, binary):
        if binary:
            return self.read(32*count)
        accepted = bytearray()
        while len(accepted) < 32*count:
            data = self.read(32*count-len(accepted))
            for (limb,) in struct.iter_unpack("<Q", data):
                if limb < GOLD:
                    accepted.extend(U64.pack(limb))
        return bytes(accepted)

    def subset(self, n, count):
        require(0 < count <= n, "invalid column count")
        perm = {}
        selected = []
        for i in range(count):
            width = (n-i).bit_length()
            mask = (1 << width) - 1
            while True:
                offset = int.from_bytes(self.read((width+7)//8), "little") & mask
                if offset < n-i:
                    break
            j = i + offset
            selected.append(perm.get(j, j))
            if j != i:
                perm[j] = perm.get(i, i)
            perm.pop(i, None)
        return sorted(selected)


class Replay:
    def __init__(self, wire, label, budget):
        self.wire = BytesIO(wire)
        self.transcript = sha256(label + b"\0")
        self.budget = budget
        self.rounds = 0
        self.splices = []

    def draw(self):
        point = Point(self.transcript.digest(), self.budget)
        self.transcript.update(b"\x03" + U64.pack(32) + point.buffer)
        self.rounds += 1
        return point

    def take(self, size):
        data = self.wire.read(size)
        require(len(data) == size, "truncated outer proof")
        return data

    def string(self, size):
        data = self.take(size)
        self.transcript.update(bstr(data))
        return data

    def elements(self, n, binary):
        data = self.take(32*n)
        if not binary:
            require(all(limb < GOLD for (limb,) in struct.iter_unpack("<Q", data)),
                    "noncanonical arithmetic field element")
        return data

    def field(self, binary):
        self.transcript.update(b"\x01" + self.elements(1, binary))

    def array(self, n, binary):
        data = self.elements(n, binary)
        self.transcript.update(b"\x02" + U64.pack(n) + data)
        return data

    def opening(self, n, positions, root, binary, omitted=None,
                convert=False, challenges=None):
        require(n > 0 and n & (n-1) == 0 and positions and positions == sorted(set(positions))
                and 0 <= positions[0] and positions[-1] < n, "invalid opening positions")
        targets = None
        if omitted is not None:
            targets, challenges = omitted
            require(len(targets) == len(positions), "wrong terminal target count")
        pivot = terminal_pivot(challenges, binary) if challenges is not None else None
        columns = []
        for i in range(len(positions)):
            start = self.wire.tell()
            data = self.elements(15 if omitted is not None else 16, binary)
            end = self.wire.tell()
            column = (restore_column(data, challenges, targets[i], binary, pivot)
                      if omitted is not None else data)
            columns.append(column)
            if convert:
                require(pivot is not None, "missing terminal conversion pivot")
                row = pivot[0]
                replacement = (column if omitted is not None else
                               column[:32*row] + column[32*(row+1):])
                self.splices.append((start, end, replacement))
        layer = {n+i: sha256(b"\x01" + col).digest() for i, col in zip(positions, columns)}
        siblings = 0
        while 1 not in layer:
            parents = {}
            for parent in sorted({i//2 for i in layer}, reverse=True):
                children = []
                for child in (2*parent, 2*parent+1):
                    if child in layer:
                        children.append(layer[child])
                    else:
                        children.append(self.take(32))
                        siblings += 1
                parents[parent] = sha256(b"\x02" + b"".join(children)).digest()
            layer = parents
        require(layer[1] == root, "sampled columns or compressed sibling hashes differ from the root")
        return siblings, columns

    def branch(self, plan, root, binary, variable, queries, omit_terminal,
               convert_terminal=False):
        depth = (16*plan.grids[0][0]).bit_length()
        self.draw().fields((plan.equations + plan.bits).bit_length(), binary)
        self.draw().fields(2, binary)
        for _ in range(2*depth + 1):
            self.field(binary)
            self.field(binary)
            self.draw().fields(1, binary)
        self.array(2, binary)
        self.draw().fields(6 if binary else 261, binary)
        openings = []
        for i, ((k, n), (child_k, _)) in enumerate(zip(plan.grids, plan.grids[1:])):
            challenges = []
            for _ in range(4):
                self.array(2, binary)
                challenges.append(self.draw().fields(1, binary))
            last = i == len(plan.grids)-2
            if last:
                child = self.array(16*child_k, binary)
            else:
                child = self.string(32)
            count = radius_queries(k, n, queries) if variable else min(n, queries)
            positions = self.draw().subset(n, count)
            challenge_values = values(b"".join(challenges), binary) if last else None
            omitted = ((terminal_targets(k, n, child, positions, binary), challenge_values)
                       if last and omit_terminal else None)
            siblings, columns = self.opening(n, positions, root, binary, omitted,
                                             convert_terminal and last, challenge_values)
            openings.append((count, siblings))
            if last:
                check_terminal(k, n, child, positions, columns, challenges, binary,
                               targets=omitted[0] if omitted is not None else None)
            else:
                root = child
                self.draw().fields(1+count, binary)
        return openings


def check(program_path, pin, packet_path, statement_path, prefix_size,
          convert_out=None):
    packet = packet_path.read_bytes()
    public = statement_path.read_bytes()
    require(20 <= prefix_size <= len(packet)-4 and packet[:7] == b"GHSWAGG", "bad envelope or cut")
    rates = {2: 0, 25: 2, 26: 4, 27: 8, 28: 16, 29: 32}
    omit_terminal = bool(packet[7] & 0x40)
    require((packet[7] & ~0x40) in rates, "unknown compact signed-wallet format")
    rate = rates[packet[7] & ~0x40]
    count, hidden, terminal = struct.unpack_from("<3I", packet, 8)
    require(count and len(public) == 1344*count and 0 < hidden <= 34, "bad wallet dimensions")
    bits = 512*count*hidden
    require(bits < 2**32, "native count message overflow")
    budget, queries, plans = program(program_path, pin, rate, bits)
    require(all(16*p.grids[-1][0] <= terminal for p in plans), "terminal cap exceeded")
    size = U32.unpack_from(packet, prefix_size)[0]
    payload = packet[prefix_size+4:]
    require(len(payload) == size, "wrong outer length")
    system = (REPO / "analysis/fixtures/signed-v2-seed41.system").read_bytes()
    require(len(system) == 96, "wrong signed system record")
    wallet = sha256(b"GH/signed-payment/issued-block/research-network/v1" +
                    system[64:] + U64.pack(count) + public).digest()
    context_prefix = bytearray(packet[:prefix_size])
    context_prefix[7] &= ~0x40
    context = sha256(b"GH/issued-signed-wallet/private-leaves/v1" + wallet + context_prefix).digest()
    label = (bstr(b"GH-issued-aggregation-v1") + bstr(b"\x02") + bstr(context) + bstr(pin) +
             bstr(U64.pack(bits//8)) +
             b"".join(b"\x01" + U64.pack(1344) + public[i:i+1344] for i in range(0, len(public), 1344)) +
             b"\0" + bstr(b"\0") + b"\0")
    replay = Replay(payload, label, budget)
    roots = [replay.string(32), replay.string(32)]
    point = replay.draw()
    point.fields(1, True)
    point.fields((count-1).bit_length(), False)
    point.fields((count-1).bit_length(), True)
    counts = replay.string(1024)
    require(all(c <= bits for (c,) in struct.iter_unpack("<I", counts)), "reconciliation count out of range")
    openings = [replay.branch(plan, root, binary, rate != 0, queries, omit_terminal,
                              convert_out is not None)
                for plan, root, binary in zip(plans, roots, (False, True))]
    require(not replay.wire.read(1), "trailing bytes after binary opening")
    if convert_out is not None:
        chunks = []
        cursor = 0
        for start, end, replacement in replay.splices:
            require(cursor <= start < end <= len(payload), "invalid terminal splice")
            chunks.extend((payload[cursor:start], replacement))
            cursor = end
        chunks.append(payload[cursor:])
        converted_prefix = bytearray(packet[:prefix_size])
        converted_prefix[7] ^= 0x40
        length = sum(map(len, chunks))
        require(length < 2**32, "converted proof exceeds the native length field")
        out = Path(convert_out)
        with TemporaryDirectory(dir=out.parent) as work:
            tmp = Path(work) / "packet"
            with tmp.open("wb") as target:
                target.write(converted_prefix)
                target.write(U32.pack(length))
                target.writelines(chunks)
            tmp.replace(out)
    return size, replay.rounds, openings


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("program", type=Path)
    parser.add_argument("pin", type=bytes.fromhex, help="program SHA-256 from a fresh native verifier")
    parser.add_argument("packet", type=Path)
    parser.add_argument("statements", type=Path)
    parser.add_argument("prefix_bytes", type=int, help="disclosed byte count from the Lean envelope reader")
    parser.add_argument("--convert-out", type=Path,
                        help="write the packet in the other terminal encoding after the transcript, Merkle and terminal checks")
    args = parser.parse_args()
    try:
        size, rounds, openings = check(args.program, args.pin, args.packet,
                                       args.statements, args.prefix_bytes, args.convert_out)
    except (ValueError, OSError, AssertionError) as exc:
        parser.exit(1, f"outer wire check failed: {exc}\n")
    print(f"Parsed {size:,} outer bytes and replayed {rounds} challenge draws.")
    for name, stages in zip(("odd", "binary"), openings):
        print(f"{name} (columns, transmitted siblings) = {stages}. Passed {stages[-1][0]} terminal RS equations.")
