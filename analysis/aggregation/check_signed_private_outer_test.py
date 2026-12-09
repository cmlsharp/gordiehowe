import struct
import unittest
from hashlib import sha256

from check_signed_private_outer import GOLD, Point, Replay
from check_signed_private_leaf_rows import mul256
from check_switch_terminal import (binary_mul, binary_inverse, check_terminal,
                                   folded_column, odd_inverse, odd_mul,
                                   restore_column, terminal_pivot, terminal_targets)


class OuterWireTest(unittest.TestCase):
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
