# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0
"""Regression and small-domain checks for packed wallet accounting."""

import itertools
import unittest
from dataclasses import replace

import packed_wallet_model as model


class PackedModel(unittest.TestCase):
    def test_paths(self):
        for n in (2, 4, 8, 16):
            for q in range(1, n+1):
                def count(positions):
                    layer = {n + i for i in positions}
                    size = 0
                    while layer != {1}:
                        size += sum((i ^ 1) not in layer for i in layer)
                        layer = {i // 2 for i in layer}
                    return size
                counts = [count(s) for s in itertools.combinations(range(n), q)]
                self.assertEqual(max(counts), model.max_siblings(n, q))
                self.assertEqual(model.ceildiv(sum(counts), len(counts)),
                                 model.multiproof_siblings(n, q))

    def test_source_and_tail(self):
        for words, measurement in ((2**15, 114656), (2**19, 218912), (2**23, 395808)):
            stages = list(model.stages(words, True))
            self.assertEqual(stages[0].rows * stages[0].k, words)
            self.assertEqual(stages[0].width, 4)
            self.assertEqual(stages[0].n, 8*stages[0].k)
            self.assertEqual(stages[1].n, 4*stages[1].k)
            self.assertEqual(sum(s.final for s in stages), 1)
            self.assertTrue(stages[-1].final)
            self.assertLessEqual(stages[-1].k, model.TERMINAL)
            self.assertLessEqual(measurement, model.opening_wire(words, worst=True))
            self.assertLess(abs(measurement-model.opening_wire(words)), measurement/100)

    def test_packed_h_accounting(self):
        self.assertEqual(model.h_peak(256, 256), 18_792_822_784)
        self.assertEqual(model.h_proof_wire(256), 603040)
        for row in model.read_csv("issued-packed-h.csv"):
            n = int(row["wallets"])
            size = int(row["opening_and_reduction_bytes"])
            self.assertEqual(int(row["model_proof_bytes"]), model.h_proof_wire(n))
            self.assertLessEqual(size, model.h_proof_wire(n, worst=True))
            self.assertEqual(model.h_peak(n, n), int(row["projected_peak_bytes"]))
            self.assertLess(int(row["peak_rss_bytes"]), model.h_peak(n, n))
            saved = int(row["input_bytes"]) - int(row["packet_bytes"])
            self.assertEqual(saved, int(row["net_bytes_saved"]))
            # These wallets omit 31,088 serialized nonce and column bytes each.
            self.assertEqual((31_088 - 34 * 32) * n - 16 - 4 * (n + 1) - size,
                             saved)
        with self.assertRaises(ValueError):
            model.h_peak(256, 257)

    def test_full_projection(self):
        plan = model.layout()
        self.assertEqual(plan.bits + plan.binary_native, 254378200064)
        self.assertEqual(plan.odd_native + plan.packet_bits, 1183080960)
        self.assertEqual((plan.binary_words, plan.odd_words), (2**34, 2**31))
        phases, expected, worst = model.report(plan)
        self.assertEqual(model.with_reserve(max(phases.values())), 215030845440)
        self.assertEqual(sum(expected.values()), 1744928)
        self.assertEqual(sum(worst.values()), 1787936)
        self.assertLessEqual(model.with_reserve(max(phases.values())), model.LIMIT)
        # An additional odd tape bit crossing the rounding threshold
        # doubles the resident encoding and must trip the guard.
        with self.assertRaisesRegex(ValueError, '256 GB'):
            model.report(replace(plan, odd_native=plan.odd_native*2))
        with self.assertRaises(ValueError):
            model.report(replace(plan, bits=plan.bits*3))

    def test_invalid_inputs(self):
        for n in (0, 2047, 2049, 2**35):
            with self.assertRaises(ValueError):
                model.opening_wire(n)
        for q in (0, 9):
            with self.assertRaises(ValueError):
                model.max_siblings(8, q)


if __name__ == "__main__":
    unittest.main()
