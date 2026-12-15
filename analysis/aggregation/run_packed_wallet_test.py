# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0
"""Admission limits and accounting for the executable packed aggregates."""

import unittest

from estimate import read_csv
from packed_wallet_model import LIMIT, wallet_plan, wallet_wire
from run_packed_wallet import check_result, parse


class PackedWalletRunner(unittest.TestCase):
    def test_server_dimensions(self):
        for early, retained, peak, binary, expected, maximum in [
                (False, 4018188, 67902863360, 1 << 31, 5342508, 5377420),
                (True, 3067916, 118185359360, 1 << 32, 4398476, 4436940)]:
            plan = wallet_plan(256, early)
            self.assertEqual(plan["retained_bytes"], retained)
            self.assertEqual(plan["max_binary_words"], binary)
            self.assertEqual(plan["odd_words"], 1 << 27)
            self.assertEqual(plan["projected_prover_bytes"], peak)
            self.assertLess(peak, LIMIT)
            self.assertEqual(sum(wallet_wire(256, early=early).values()), expected)
            self.assertEqual(sum(wallet_wire(256, early=early, worst=True).values()), maximum)

    def test_limit(self):
        # Crossing a binary padding boundary can exhaust the budget
        # even when the Goldilocks commitment would still fit.
        with self.assertRaisesRegex(ValueError, "256 GB"):
            wallet_plan(600, early=True)
        for bad in (0, -1, 1024, 1 << 64):
            with self.assertRaises(ValueError):
                wallet_plan(bad)
        with self.assertRaises(ValueError):
            wallet_wire(1, 4097)

    def test_complete_measurements(self):
        statements = {}
        for row in read_csv("issued-packed-wallet.csv"):
            n = int(row["lanes"])
            early = row["mode"] == "packed-rounds"
            plan = wallet_plan(n, early)
            self.assertEqual(plan["projected_prover_bytes"], int(row["projected_prover_bytes"]))
            self.assertLess(int(row["producer_rss_bytes"]), plan["projected_prover_bytes"])
            size = int(row["aggregate_bytes"])
            self.assertEqual(int(row["input_bytes"])-size, int(row["net_saved_bytes"]))
            key = (int(row["input_bytes"]), row["statements_sha256"])
            self.assertEqual(statements.setdefault(n, key), key)
            fresh = dict(lanes=n, accepted=1, bytes=size)
            check_result(plan, row, fresh, size, n*1344, early)
            expected = sum(wallet_wire(n, int(row["sha_blocks"]), early=early).values())
            self.assertLess(abs(expected-size), size/100)
            for field in ("accepted", "binary_words", "retained_bytes", "odd_bytes"):
                with self.assertRaises(ValueError):
                    check_result(plan, dict(row, **{field: 0}), fresh, size, n*1344, early)
            with self.assertRaises(ValueError):
                check_result(plan, row, dict(fresh, accepted=0), size, n*1344, early)
        self.assertEqual(set(statements), {1, 8, 32})

    def test_log_record(self):
        self.assertEqual(parse("other\nRESULT lanes=32 accepted=1\n", "RESULT"),
                         {"lanes": "32", "accepted": "1"})
        for log in ("", "RESULT a=1\nRESULT a=2\n"):
            with self.assertRaises(ValueError):
                parse(log, "RESULT")


if __name__ == "__main__":
    unittest.main()
