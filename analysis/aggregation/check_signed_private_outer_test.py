import struct
import unittest
from hashlib import sha256
from io import BytesIO

from check_outer_algebra import Field, SwitchStage, gkr_reduction, switch_pullback, verify_algebra
from check_signed_private_outer import FieldPlan, GOLD, Point, Replay, disclosed_size
from check_signed_private_leaf_rows import mul256
from check_signed_private_program import packed_schedule, public_columns
from check_switch_terminal import (binary_evaluations, binary_mul, binary_inverse, binary_point,
                                   check_terminal,
                                   folded_column, odd_inverse, odd_mul,
                                   restore_column, terminal_pivot, terminal_targets)


def wallet_lane(hidden, split):
    full, visible, controls = bytearray(1328), bytearray(1328), bytearray()

    def append(data, include=True):
        full.extend(data)
        if include:
            visible.extend(data)

    def control(n):
        raw = struct.pack("<I", n)
        controls.extend(raw)
        append(raw)

    for binary, prefix, queries, lengths, short in (
            (False, 26608, 49, [0, 1470], 8),
            (True, 30672, 34, [split, 37, 1836-split-37], 2)):
        missing = 64*hidden if binary else 0
        append(bytes(prefix-missing))
        append(bytes(missing), False)
        sent = 0
        for r, n in enumerate(lengths):
            control(n)
            for _ in range(n):
                append(bytes(short if r % 2 else 16), not binary or sent % 34 >= hidden)
                sent += 1
        control(queries)
        append(bytes(32*queries))
    append(bytes(32))
    return struct.pack("<II", len(full), len(controls)) + controls + visible + bytes(32*hidden)


class OuterWireTest(unittest.TestCase):
    def test_compact_schedule_checks_the_next_height(self):
        def plan(child, height):
            return BytesIO(struct.pack("<10Q", 3, 6129, 65536, 128,
                                       child, 8192, height, 48, 512, 16))

        grids, rows = packed_schedule(plan(767, 8))
        self.assertEqual(rows, [128, 8, 16])
        self.assertEqual(grids[1], (767, 8192))
        for child, height in ((766, 8), (767, 0), (767, 7), (767, 16)):
            with self.assertRaises(ValueError):
                packed_schedule(plan(child, height))

    def test_compact_binary_rs_uses_subfield_nodes(self):
        for bits in (16, 32):
            def value(i):
                x = binary_point(i, bits)
                return 9 ^ mul256(x, (1 << 251) + 3) ^ mul256(x, x)

            positions = [1, 7, 83, 2**bits-1]
            predicted = binary_evaluations([value(i) for i in range(7)], positions, bits)
            self.assertEqual(list(predicted), [value(i) for i in positions])

    def test_compact_tags_are_minimal_and_bound_to_omissions(self):
        def expand(data, binary, missing=None):
            return Replay(data, b"fixture", 65536).packed_column(65536, 4, binary, missing)

        odd = struct.pack("<7Q", 4, 1, 2, 3, 4, 5, 6)
        self.assertEqual(expand(bytes([0xe4]) + odd, False),
                         struct.pack("<16Q", 0, 0, 0, 0, 4, 0, 0, 0, 1, 0, 2, 0, 3, 4, 5, 6))
        self.assertEqual(expand(bytes([4, 1, 0]), True, 0), (1).to_bytes(32, "little") + bytes(64))
        for packet, binary, missing in ((bytes([1, 1, 0]), True, 0),
                                        (bytes([1, 0, 0]), True, None),
                                        (bytes([2, 1])+bytes(15), True, None),
                                        (bytes([3, 1])+bytes(31), True, None),
                                        (bytes([1])+struct.pack("<Q", GOLD), False, None),
                                        (bytes([2, 1])+bytes(15), False, None)):
            with self.assertRaises(ValueError):
                expand(packet, binary, missing)

    def test_public_leaf_pins_follow_both_wallets_through_each_encoding(self):
        for hidden in (1, 5):
            packet = bytearray(20) + wallet_lane(hidden, 17) + wallet_lane(hidden, 41)
            packet[:7] = b"GHSWAGG"
            struct.pack_into("<3I", packet, 8, 2, hidden, 4096)
            packet.extend(struct.pack("<I", 0))
            first_end = 20 + len(wallet_lane(hidden, 17))
            for i in range(hidden):
                packet[first_end-32*(hidden-i):first_end-32*(hidden-i-1)] = bytes([1+i])*32
                second_digest = len(packet)-4-32*(hidden-i)
                packet[second_digest:second_digest+32] = bytes([9+i])*32
            for policy, variable in ((2, False), (27, True)):
                for flag in (0, 0x40):
                    packet[7] = policy | flag
                    count, wallets = public_columns(packet, variable)
                    self.assertEqual(count, hidden)
                    self.assertEqual(len(wallets), 2)
                    for wallet, base in zip(wallets, (1, 9)):
                        for j in range(hidden):
                            start = wallet.digest_start + 32*j
                            self.assertEqual(packet[start:start+32], bytes([base+j])*32)
                            self.assertEqual(len(wallet.sources[j]), 54)
                            first_word = wallet.nonce_start + 34*64 + 4
                            self.assertEqual(wallet.sources[j][0], (first_word + 16*j, False))
                            if base == 1:
                                second_word = first_word + 17*16 + 4 + (34+j-17)*2
                                self.assertEqual(wallet.sources[j][1], (second_word, True))
                            else:
                                self.assertEqual(wallet.sources[j][1], (first_word + 16*(34+j), False))
                packet[7] |= 0x80
                with self.assertRaisesRegex(ValueError, "wrong aggregate policy"):
                    public_columns(packet, variable)
            packet[7] = 2
            with self.assertRaisesRegex(ValueError, "truncated outer length"):
                public_columns(packet[:-1], False)

    def test_disclosed_size_follows_wallet_run_boundaries(self):

        for hidden in (1, 5, 34):
            prefix = bytes(20) + wallet_lane(hidden, 17) + wallet_lane(hidden, 45)
            self.assertEqual(disclosed_size(prefix + b"tail", 2, hidden), len(prefix))
            damaged = bytearray(prefix)
            damaged[28] ^= 1
            with self.assertRaisesRegex(ValueError, "controls differ"):
                disclosed_size(damaged, 2, hidden)
            with self.assertRaisesRegex(ValueError, "truncated"):
                disclosed_size(prefix[:-1], 2, hidden)

    def test_gkr_quadratic_at_nonboolean_points(self):
        for binary in (False, True):
            f = Field(binary)
            scalar = (lambda x: x) if binary else (lambda x: (x, 0, 0, 0))
            rounds = []
            target = f.zero
            for r in map(scalar, [3, 11, 7, 19]):
                const, quad = scalar(9), scalar(5)
                lin = f.sub(f.sub(target, f.add(const, const)), quad)
                def evaluate(x):
                    return f.add(const, f.mul(x, f.add(lin, f.mul(quad, x))))
                rounds.append((const, evaluate(f.eta), r))
                target = evaluate(r)
            self.assertEqual(gkr_reduction(f, rounds)[0], target)

    def test_switch_pullback_agrees_with_forward_linear_forms(self):
        for binary in (False, True):
            f = Field(binary)
            scalar = (lambda x: x) if binary else (lambda x: (x, 0, 0, 0))
            first = SwitchStage(5, 16, [(f.zero, f.zero, scalar(r)) for r in (2, 4, 3, 7)],
                                [1, 8], [], list(map(scalar, [9, 3, 5])))
            last = SwitchStage(1, 16, [(f.zero, f.zero, scalar(r)) for r in (3, 2, 1, 6)],
                               [], [], [])
            vector = list(map(scalar, range(80)))
            child = list(map(scalar, range(13, 29)))
            def fold(row, stage):
                for _, _, r in stage.rounds:
                    half = len(row)//2
                    row = [f.add(x, f.mul(r, f.sub(y, x)))
                           for x, y in zip(row[:half], row[half:])]
                return row[0]
            forwarded = [f.zero]*16
            for j in range(5):
                basis = [scalar(int(i == j)) for i in range(5)]
                raw = b"".join(x.to_bytes(32, "little") if binary else struct.pack("<4Q", *x)
                               for x in basis)
                query = terminal_targets(5, 16, raw, first.positions, binary)
                forwarded[j] = f.add(f.mul(first.batch[0], fold(vector[16*j:16*j+16], first)),
                                     f.dot(first.batch[1:], query))
            expected = f.mul(fold(forwarded, last), child[0])
            root, extra = switch_pullback(f, [first, last], child)
            self.assertEqual(f.add(f.dot(vector, root), extra), expected)

    def test_algebra_rejects_changed_gkr_bit_count_and_nonterminal_claim(self):
        for binary in (False, True):
            f = Field(binary)
            zero, one = f.zero, f.one
            plan = FieldPlan([(16, 64), (1, 16), (1, 16)], 0, 256, 0,
                             list(range(256)), memoryview(b""))
            u = [zero]*(6 if binary else 261)
            u[1] = u[5] = one
            gate = [zero]*9
            rounds = [(zero, zero, one)]*(2*plan.cells.bit_length())
            switch = [(zero, zero, one)]*4
            stages = [SwitchStage(16, 64, switch, [1], [zero], [one, one]),
                      SwitchStage(1, 16, switch, [], [], [])]
            counts = [0]*256

            def check():
                verify_algebra(f, plan, 3, counts, gate, [zero, zero], rounds,
                               [zero, zero], one, [zero, zero], u, stages, [zero]*16)

            check()
            counts[0] = 1
            with self.assertRaisesRegex(ValueError, "accumulated switch"):
                check()
            counts[0] = 0
            stages[0].folded[0] = one
            with self.assertRaisesRegex(ValueError, "accumulated switch"):
                check()
            stages[0].folded[0] = zero
            rounds[-1] = (one, zero, one)
            with self.assertRaisesRegex(ValueError, "accumulated switch"):
                check()

    def test_sparse_sibling_order(self):
        columns = [bytes([i]) * 512 for i in range(8)]
        tree = {8+i: sha256(b"\x01" + col).digest() for i, col in enumerate(columns)}
        for i in reversed(range(1, 8)):
            tree[i] = sha256(b"\x02" + tree[2*i] + tree[2*i+1]).digest()
        positions = [1, 2, 6]
        leaves = b"".join(columns[i] for i in positions)
        siblings = [tree[i] for i in (15, 11, 8, 6)]
        valid = leaves + b"".join(siblings)
        replay = Replay(valid, b"fixture", 65536)
        self.assertEqual(replay.opening(8, positions, tree[1], True), (4, [columns[i] for i in positions]))
        self.assertEqual(replay.wire.tell(), len(valid))
        changed_column = bytes([leaves[0] ^ 1]) + leaves[1:] + b"".join(siblings)
        swapped = leaves + b"".join([siblings[1], siblings[0], *siblings[2:]])
        for damaged in (valid[:-1], changed_column, swapped):
            with self.assertRaises(ValueError):
                Replay(damaged, b"fixture", 65536).opening(8, positions, tree[1], True)

    def test_field_encodings(self):
        valid = struct.pack("<4Q", 0, 12, 3, GOLD-1)
        invalid = struct.pack("<4Q", 0, 12, 3, GOLD)
        self.assertEqual(Replay(valid, b"fixture", 32).elements(1, False), valid)
        with self.assertRaisesRegex(ValueError, "noncanonical"):
            Replay(invalid, b"fixture", 32).elements(1, False)
        self.assertEqual(Replay(invalid, b"fixture", 32).elements(1, True), invalid)

    def test_challenge_rejection_preserves_limb_order(self):
        point = Point(bytes(32), 48)
        point.buffer = struct.pack("<6Q", 1, GOLD, GOLD+1, 2, 3, 4)
        self.assertEqual(point.fields(1, False), struct.pack("<4Q", 1, 2, 3, 4))
        self.assertEqual(point.offset, 48)

    def test_terminal_checks_both_fields(self):
        a = (1 << 255) + 37
        b = (1 << 253) + 473
        self.assertEqual(binary_mul(a, b), mul256(a, b))
        self.assertEqual(mul256(a, binary_inverse(a)), 1)
        for binary in (True, False):
            k, n = 5, 16
            def point(i):
                return i if binary else pow(7, i*((GOLD-1)//n), GOLD)

            def value(x):
                if binary:
                    return (a ^ mul256(b, x) ^ mul256(21, mul256(x, x))).to_bytes(32, "little")
                return struct.pack("<4Q", *((i + 3*x + i*x*x) % GOLD for i in range(4)))

            child = b"".join(value(point(i)) for i in range(k))
            positions = [0, 4, 7, 14]
            columns = [value(point(i))*16 for i in positions]
            rs = [value(point(i)) for i in range(4)]
            check_terminal(k, n, child, positions, columns, rs, binary)
            wrong = columns.copy()
            wrong[-1] = value(point(13))*16
            with self.assertRaisesRegex(ValueError, "terminal Reed"):
                check_terminal(k, n, child, positions, wrong, rs, binary)

    def test_omitted_terminal_boolean_and_sparse_challenges(self):
        self.assertEqual(odd_mul((3, 5, 7, 11), odd_inverse((3, 5, 7, 11))),
                         (1, 0, 0, 0))
        for binary in (True, False):
            k, n = 5, 16
            encode = (lambda x: x.to_bytes(32, "little")) if binary else (
                lambda x: struct.pack("<4Q", x, 0, 0, 0))
            child = b"".join(encode(i+1) for i in range(k))
            positions = [0, 3, 7]
            for coordinates, expected_row in (([1, 0, 1, 0], 10), ([2, 0, 1, 3], 2)):
                challenges = [x if binary else (x, 0, 0, 0) for x in coordinates]
                self.assertEqual(terminal_pivot(challenges, binary)[0], expected_row)
                raw = [encode(x) for x in coordinates]
                # Construct a valid full column with a constant row value at
                # each queried position, then omit the selected canonical word.
                targets = terminal_targets(k, n, child, positions, binary)
                full = [(encode(t) if binary else struct.pack("<4Q", *t))*16
                        for t in targets]
                short = [col[:32*expected_row] + col[32*(expected_row+1):] for col in full]
                self.assertEqual(check_terminal(k, n, child, positions, short, raw,
                                                binary, omitted=True), full)
                self.assertEqual(restore_column(short[0], challenges, targets[0], binary),
                                 full[0])
                with self.assertRaisesRegex(ValueError, "column size"):
                    check_terminal(k, n, child, positions, full, raw, binary, omitted=True)

    def test_omitted_terminal_restores_distinct_rows(self):
        for binary in (True, False):
            challenges = [2, 0, 1, 3]
            points = challenges if binary else [(x, 0, 0, 0) for x in challenges]
            row = terminal_pivot(points, binary)[0]
            full = b"".join((i*i+7).to_bytes(32, "little") if binary else
                            struct.pack("<4Q", i*i+7, 2*i+3, i+5, 1)
                            for i in range(16))
            wanted = folded_column(full, points, binary)
            short = full[:32*row] + full[32*(row+1):]
            self.assertEqual(restore_column(short, points, wanted, binary), full)

    def test_omitted_terminal_authenticates_restored_column(self):
        full = [i.to_bytes(32, "little")*16 for i in range(8)]
        tree = {8+i: sha256(b"\x01" + col).digest() for i, col in enumerate(full)}
        for i in reversed(range(1, 8)):
            tree[i] = sha256(b"\x02" + tree[2*i] + tree[2*i+1]).digest()
        positions = [1, 2, 6]
        challenges = [1, 0, 1, 0]
        row = terminal_pivot(challenges, True)[0]
        short = [full[i][:32*row] + full[i][32*(row+1):] for i in positions]
        siblings = [tree[i] for i in (15, 11, 8, 6)]
        wire = b"".join(short + siblings)
        targets = positions
        replay = Replay(wire, b"fixture", 65536)
        self.assertEqual(replay.opening(8, positions, tree[1], True,
                                        (targets, challenges), convert=True),
                         (4, [full[i] for i in positions]))
        self.assertEqual(replay.wire.tell(), len(wire))
        self.assertEqual(len(replay.splices), len(positions))
        full_wire = b"".join(full[i] for i in positions) + b"".join(siblings)
        full_replay = Replay(full_wire, b"fixture", 65536)
        self.assertEqual(full_replay.opening(8, positions, tree[1], True,
                                             convert=True, challenges=challenges),
                         (4, [full[i] for i in positions]))
        def apply_splices(data, splices):
            chunks, cursor = [], 0
            for start, end, replacement in splices:
                chunks.extend((data[cursor:start], replacement))
                cursor = end
            return b"".join((*chunks, data[cursor:]))
        self.assertEqual(apply_splices(full_wire, full_replay.splices), wire)
        self.assertEqual(apply_splices(wire, replay.splices), full_wire)
        damaged = bytes([wire[0] ^ 1]) + wire[1:]
        with self.assertRaisesRegex(ValueError, "root"):
            Replay(damaged, b"fixture", 65536).opening(8, positions, tree[1], True,
                                                        (targets, challenges))

    def test_omitted_terminal_rejects_noncanonical_odd_word(self):
        bad = struct.pack("<4Q", GOLD, 0, 0, 0) + bytes(14*32)
        with self.assertRaisesRegex(ValueError, "noncanonical"):
            restore_column(bad, [(0, 0, 0, 0)]*4, (0, 0, 0, 0), False)

    def test_fold_uses_high_row_bit_first(self):
        column = b"".join(i.to_bytes(32, "little") for i in range(16))
        point = [1, 0, 1, 0]
        self.assertEqual(folded_column(column, point, True), 10)
        self.assertEqual(folded_column(column, [(i, 0, 0, 0) for i in point], False), (10, 0, 0, 0))


if __name__ == "__main__":
    unittest.main()
