import struct
import unittest
from hashlib import sha256

from check_signed_private_outer import GOLD, Replay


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
        self.assertEqual(replay.opening(8, positions, tree[1], True), 4)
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


if __name__ == "__main__":
    unittest.main()
