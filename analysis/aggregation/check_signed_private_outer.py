#!/usr/bin/env python3
"""Check a signed-column outer proof against its pinned public program.

The default replays the transcript, authenticates the openings and checks the
terminal codes. --check-algebra also checks every GKR and code-switch claim.
"""

import argparse
from dataclasses import dataclass
from hashlib import sha256
from io import BytesIO
from pathlib import Path
from tempfile import TemporaryDirectory
import struct
import sys

from signed_private_envelope import disclosed_size
from check_signed_private_leaf_rows import require
from check_signed_private_program import (COMPACT_TAG, CORNER, PROGRAM_TAG, RATE_TAG, exact,
                                          packed_schedule, schedule, word)
from check_outer_algebra import Field, SwitchStage, verify_algebra
from check_switch_terminal import (GOLD, binary_mul, binary_point, check_terminal, folded_column,
                                   restore_column, terminal_pivot, terminal_targets, values)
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
    pad: int
    locations: list[int]
    corners: memoryview
    rows: list[int] | None = None

    def height(self, stage):
        return self.rows[stage] if self.rows else 16

    @property
    def cells(self):
        return self.height(0) * self.grids[0][0]


def program(path, pin, rate, bits, algebra=False, packed=False):
    with path.open("rb") as f:
        if algebra:
            # Use the exact bytes validated by the pin for all arithmetic checks.
            data = f.read()
            digest = sha256(data)
            f = BytesIO(data)
        else:
            digest = sha256()
            for chunk in iter(lambda: f.read(1 << 20), b""):
                digest.update(chunk)
        require(digest.digest() == pin, "program digest differs from the public pin")
        f.seek(0)
        if packed:
            require(exact(f, len(COMPACT_TAG)) == COMPACT_TAG, "expected the compact program")
        elif rate:
            require(exact(f, len(RATE_TAG)) == RATE_TAG, "expected the variable-query program")
        require(exact(f, len(PROGRAM_TAG)) == PROGRAM_TAG, "unexpected program kind")
        budget, queries = word(f), word(f)
        require((budget, queries) == (65536, 186 if packed else 178), "unexpected signed-column profile")
        fields = []
        for _ in range(2):
            if packed:
                grids, rows = packed_schedule(f)
            else:
                rows = None
                grids = schedule(f)
                for k, n in grids:
                    require(n == max(16, 1 << ((rate or 8)*k - 1).bit_length()), "wrong grid rate")
                require(all(c == (k+15)//16 for (k, _), (c, _) in zip(grids, grids[1:])),
                        "wrong child dimension")
            cells = (rows[0] if rows else 16) * grids[0][0]
            equations, corners = word(f), word(f)
            if algebra:
                start = f.tell()
                raw = memoryview(data)[start:start + CORNER.size * corners]
                require(len(raw) == CORNER.size * corners, "truncated program corners")
            else:
                raw = memoryview(b"")
            f.seek(CORNER.size * corners, 1)
            pad = word(f)
            require(word(f) == bits, "wrong number of reconciled bits")
            if algebra:
                locations = [word(f) for _ in range(bits)]
                require(all(i < cells for i in locations), "nonce bit lies outside the source table")
            else:
                f.seek(U64.size*bits, 1)
                locations = []
            require(word(f) == 0, "unexpected additional linear maps")
            require(pad < cells, "pad lies outside the source table")
            fields.append(FieldPlan(grids, equations, bits, pad, locations, raw, rows))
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
        data = self.elements(1, binary)
        self.transcript.update(b"\x01" + data)
        return data

    def array(self, n, binary):
        data = self.elements(n, binary)
        self.transcript.update(b"\x02" + U64.pack(n) + data)
        return data

    def packed_column(self, n, rows, binary, missing):
        """Expand to canonical 32-byte Merkle preimages before authentication."""
        tags = int.from_bytes(self.take(rows//4), "little")
        bits = 16 if n <= 65536 else 32
        result = bytearray()
        for row in range(rows):
            tag = (tags >> (2*row)) & 3
            if row == missing:
                require(tag == 0, "nonzero omitted coordinate tag")
                continue
            if tag == 0:
                result.extend(bytes(32))
            elif binary:
                data = self.take((0, bits//8, 16, 32)[tag])
                x = binary_point(int.from_bytes(data, "little"), (0, bits, 128, 0)[tag])
                require(x, "noncanonical binary zero")
                if tag >= 2:
                    # A proper subfield is exactly the fixed set of its Frobenius.
                    power = x
                    for _ in range(bits if tag == 2 else 128):
                        power = binary_mul(power, power)
                    require(power != x, "nonminimal binary tag")
                result.extend(x.to_bytes(32, "little"))
            else:
                data = self.take((0, 8, 16, 32)[tag])
                limbs = struct.unpack(f"<{len(data)//8}Q", data)
                require(max(limbs) < GOLD, "noncanonical arithmetic limb")
                if tag == 3:
                    require(limbs[1] or limbs[3], "nonminimal extension tag")
                    result.extend(data)
                else:
                    require(limbs[-1], "nonminimal arithmetic tag")
                    result.extend(struct.pack("<4Q", limbs[0], 0, limbs[1] if tag == 2 else 0, 0))
        return bytes(result)

    def opening(self, n, positions, root, binary, omitted=None,
                convert=False, challenges=None, rows=16, packed=False):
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
            if packed:
                data = self.packed_column(n, rows, binary, pivot[0] if omitted is not None else None)
            else:
                data = self.elements(rows - int(omitted is not None), binary)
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
               convert_terminal=False, algebra=None):
        field = Field(binary)

        def draw(n):
            return field.decode(self.draw().fields(n, binary))

        def scalars(n):
            return field.decode(b"".join(self.field(binary) for _ in range(n)))

        gate = draw((plan.equations + plan.bits).bit_length())
        gate_mix = draw(2)
        gkr = []
        for _ in range(2 * plan.cells.bit_length()):
            h0, h_eta = scalars(2)
            r, = draw(1)
            gkr.append((h0, h_eta, r))
        terminal = scalars(2)
        alpha, = draw(1)
        factors = field.decode(self.array(2, binary))
        initial = draw(6 if binary else 261)
        openings = []
        stages = []
        for i, ((k, n), (child_k, _)) in enumerate(zip(plan.grids, plan.grids[1:])):
            challenges = []
            rounds = []
            rows = plan.height(i)
            packed = plan.rows is not None and i == 0
            for _ in range(rows.bit_length()-1):
                h0, h2 = field.decode(self.array(2, binary))
                challenges.append(self.draw().fields(1, binary))
                rounds.append((h0, h2, field.decode(challenges[-1])[0]))
            last = i == len(plan.grids)-2
            if last:
                child = self.array(plan.height(i+1)*child_k, binary)
            else:
                child = self.string(32)
            count = radius_queries(k, n, queries) if variable else min(n, queries)
            positions = self.draw().subset(n, count)
            challenge_values = values(b"".join(challenges), binary) if last else None
            bits = (16 if n <= 65536 else 32) if packed else 0
            omitted = ((terminal_targets(k, n, child, positions, binary, bits), challenge_values)
                       if last and omit_terminal else None)
            siblings, columns = self.opening(n, positions, root, binary, omitted,
                                             convert_terminal and last, challenge_values, rows, packed)
            openings.append((count, siblings))
            folded = []
            batch = []
            if last:
                check_terminal(k, n, child, positions, columns, challenges, binary,
                               targets=omitted[0] if omitted is not None else None)
            else:
                root = child
                batch = draw(1+count)
                if algebra is not None:
                    pts = [r for _, _, r in rounds]
                    folded = [folded_column(col, pts, binary) for col in columns]
            stages.append(SwitchStage(k, n, rounds, positions, folded, batch, packed))
        if algebra is not None:
            fingerprint, counts = algebra
            verify_algebra(field, plan, fingerprint, counts, gate, gate_mix, gkr,
                           terminal, alpha, factors, initial, stages, field.decode(child))
        return openings


def check(program_path, pin, packet_path, statement_path, prefix_size=None,
          convert_out=None, check_algebra=False):
    packet = packet_path.read_bytes()
    public = statement_path.read_bytes()
    require(len(packet) >= 24 and packet[:7] == b"GHSWAGG", "bad envelope")
    rates = {2: 0, 25: 2, 26: 4, 27: 8, 28: 16, 29: 32}
    omit_terminal = bool(packet[7] & 0x40)
    packed = packet[7] == 0xc2
    require(packed or (packet[7] & ~0x40) in rates, "unknown compact signed-wallet format")
    require(not packed or convert_out is None, "conversion requires a fixed-height proof")
    rate = 0 if packed else rates[packet[7] & ~0x40]
    count, hidden, terminal = struct.unpack_from("<3I", packet, 8)
    require(count and len(public) == 1344*count and 0 < hidden <= 34 and terminal >= 16,
            "bad wallet dimensions")
    discovered = disclosed_size(packet, count, hidden)
    require(prefix_size is None or discovered == prefix_size, "disclosed prefix differs from supplied cut")
    prefix_size = discovered
    require(prefix_size+4 <= len(packet), "missing outer proof length")
    bits = 512*count*hidden
    require(bits < 2**32, "native count message overflow")
    budget, queries, plans = program(program_path, pin, rate, bits, check_algebra, packed)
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
    fingerprint = int.from_bytes(point.fields(1, True), "little")
    point.fields((count-1).bit_length(), False)
    point.fields((count-1).bit_length(), True)
    counts = struct.unpack("<256I", replay.string(1024))
    require(all(c <= bits for c in counts), "reconciliation count out of range")
    algebra = (fingerprint, counts) if check_algebra else None
    openings = [replay.branch(plan, root, binary, packed or rate != 0, queries, omit_terminal,
                              convert_out is not None, algebra)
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
    parser.add_argument("prefix_bytes", type=int, nargs="?",
                        help="optional expected disclosed byte count from the Lean envelope reader")
    parser.add_argument("--check-algebra", action="store_true",
                        help="verify the pinned source equations, bit counts and all switch targets")
    parser.add_argument("--convert-out", type=Path,
                        help="write the packet in the other terminal encoding after the transcript, Merkle and terminal checks")
    args = parser.parse_args()
    try:
        size, rounds, openings = check(args.program, args.pin, args.packet,
                                       args.statements, args.prefix_bytes, args.convert_out, args.check_algebra)
    except (ValueError, OSError, AssertionError) as exc:
        parser.exit(1, f"outer wire check failed: {exc}\n")
    print(f"Parsed {size:,} outer bytes and replayed {rounds} challenge draws.")
    if args.check_algebra:
        print("Verified both GKR reductions, bit reconciliation and every accumulated switch target.")
    for name, stages in zip(("odd", "binary"), openings):
        print(f"{name} (columns, transmitted siblings) = {stages}. Passed {stages[-1][0]} terminal RS equations.")
