#!/usr/bin/env python3
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

"""Tests of polynomial_rounds.py.

Usage: python3 analysis/polynomial_rounds_test.py

The rows are the tableaus of lib/gordiehowe/tests/gordiehowe_ligero_choice_test.cc's
PolynomialTest and SecondBatch, whose values the C++ solver must return.
"""
import pathlib
import sys
import unittest
from fractions import Fraction

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
import polynomial_rounds as po  # noqa: E402
import plan_rounds as pr  # noqa: E402

G = 2 ** 64 - 2 ** 32 + 1
P256 = 2 ** 256 - 2 ** 224 + 2 ** 192 + 2 ** 96 - 1
# name, N, k, q, half, then without the second batching (s, A, systems, t) and with it (s, A, t).
ROWS = [
    ("mDL H", 4069, 339, 2 ** 128, 227, (14, 1221, 2192, 65), (14, 692, 44)),
    ("mDL A", 1367, 341, P256, 227, (4, 690, 1217, 109), (4, 686, 108)),
    ("ML-DSA H", 3392, 282, 2 ** 128, 227, (12, 1018, 1371, 65), (12, 576, 44)),
    ("ML-DSA A", 2560, 512, G ** 2, 227, (15, 1177, 4412, 99), (15, 1039, 85)),
    ("H wide", 4069, 339, 2 ** 256, 472, (7, 1197, 6599, 130), (7, 685, 89)),
    ("A wide", 3072, 512, G ** 4, 472, (8, 1273, 1445, 177), (8, 1032, 144)),
]


class PolynomialRounds(unittest.TestCase):
    def test_second_batch_rule(self):
        for name, N, k, q, half, _, (s, A, t) in ROWS:
            for pf in (True, False):
                self.assertEqual(po.second_batch_parameters(N, k, q, half, pf, True), (s, A, t),
                                 name)
            r = po.check(N, k, s, A, t, 0, 1, q, True, True, half, products=True)
            self.assertEqual(r["constraint"], Fraction(2, q))
            # One column fewer misses the target.
            with self.assertRaises(ValueError):
                po.check(N, k, s, A, t - 1, 0, 1, q, True, True, half, products=True)
            # Another cutoff is not the rule's.
            with self.assertRaises(ValueError):
                po.check(N, k, s, A + 1, t, 0, 1, q, True, True, half, products=True)

    def test_first_rule_rounds(self):
        for name, N, k, q, half, (s, A, L, t), _ in ROWS:
            r = po.check(N, k, s, A, t, L, 1, q, name != "mDL A", False, half, products=True)
            self.assertEqual(r["constraint"], Fraction(1, q))
            with self.assertRaises(ValueError):
                po.check(N, k, s, A, t, L + 1, 1, q, True, False, half, products=True)

    def test_bits(self):
        # The values the C++ test holds, to three decimals.
        want = {"mDL H": (143.556, 127.0, 114.230), "ML-DSA A": (145.228, 127.0, 113.767),
                "A wide": (273.856, 255.0, 237.033)}
        for name, N, k, q, half, _, (s, A, t) in ROWS:
            if name not in want:
                continue
            r = po.rounds(N, k, s, A, t, 0, 1, q, True, True)
            got = tuple(-po.log2_fraction(r[x]) for x in ("batching", "constraint", "column"))
            for g, w in zip(got, want[name]):
                self.assertAlmostEqual(g, w, places=2, msg=name)

    def test_targets(self):
        # 2 / q is 2^-127 in GF(2^128) and above it in Goldilocks^2.
        self.assertIsNotNone(po.second_batch_parameters(4069, 339, 2 ** 128, 254, True))
        self.assertIsNone(po.second_batch_parameters(4069, 339, 2 ** 128, 255, True))
        self.assertIsNone(po.second_batch_parameters(2560, 512, G ** 2, 254, True))
        self.assertIsNone(po.second_batch_parameters(1024, 512, G ** 2, 227, True))
        with self.assertRaises(ValueError):
            po.rounds(4069, 339, 14, 692, 44, 0, 2, 2 ** 128, True, True)

    def test_profiles(self):
        self.assertTrue(pr.PROFILES["v2"]["second_batching"])
        self.assertTrue(pr.PROFILES["v2q"]["second_batching"])


if __name__ == "__main__":
    unittest.main()
