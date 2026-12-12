#!/usr/bin/env python3
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

"""Tests of gpu_compare.py's parsing and summaries."""

import unittest

import gpu_compare


PROOFS = """GH_RUN witness=2.000 assemble=0.2 late=0.8 bytes=126828
PQ_RESULT 20.0 50.0 23.0 126828 1
GH_RUN witness=3.000 assemble=0.2 late=0.8 bytes=126828
PQ_RESULT 10.0 40.0 21.0 126828 1
GH_RUN witness=1.000 assemble=0.2 late=0.8 bytes=126828
PQ_RESULT 12.0 44.0 22.0 126828 1
"""

ISSUED = ("ISSUED_STANDALONE_LEAVES backend=leaf lanes=2 private_leaves=2 "
          "terminal_cells=4096 rate_denominator=0 input_bytes=253784 "
          "omitted_bytes=1828 digest_bytes=64 outer_bytes=515904 "
          "aggregate_bytes=768028 rep=1 prove_ms=3505.539 verify_ms=1142.810 "
          "terminal_coordinates=15 accepted=1\n")


PQMDOC = ("PQMDOC_RUN profile=v2 arm=fq attrs=1 rep=2 mode=single "
          "witness=8.900 assemble=0.186 late=1.598 setup_p=0.421 commit=47.229 "
          "prove=214.608 setup_v=0.425 verify=78.523 verify_parse=0.059 "
          "bytes=154054 H_commit=19.808\n")


class GpuCompareTest(unittest.TestCase):
    def test_pq_mdoc_records(self):
        records = gpu_compare.parse("pqmdoc", PQMDOC)
        self.assertEqual(len(records), 1)
        self.assertAlmostEqual(records[0]["prove_ms"], 8.9 + 47.229 + 214.608)
        self.assertAlmostEqual(records[0]["verify_ms"], 78.523)
        self.assertEqual(records[0]["bytes"], 154054)

    def test_proof_records_add_the_witness_time(self):
        records = gpu_compare.parse("proof", PROOFS)
        self.assertEqual(len(records), 3)
        self.assertAlmostEqual(records[0]["prove_ms"], 72.0)
        self.assertAlmostEqual(records[1]["commit_ms"], 10.0)
        self.assertTrue(all(r["ok"] for r in records))

    def test_summary_drops_the_first_proof(self):
        stats = gpu_compare.summarize(gpu_compare.parse("proof", PROOFS))
        self.assertAlmostEqual(stats["prove_ms"], (53.0 + 57.0) / 2)
        self.assertEqual(stats["bytes"], 126828)

    def test_a_rejected_proof_fails_the_run(self):
        bad = PROOFS.replace("126828 1\nGH_RUN witness=1.000",
                             "126828 0\nGH_RUN witness=1.000")
        self.assertIsNone(gpu_compare.summarize(gpu_compare.parse("proof", bad)))

    def test_aggregate_records(self):
        records = gpu_compare.parse("aggregate", ISSUED)
        self.assertEqual(len(records), 1)
        self.assertAlmostEqual(records[0]["prove_ms"], 3505.539)
        self.assertEqual(records[0]["bytes"], 768028)
        self.assertAlmostEqual(
            gpu_compare.summarize(records)["verify_ms"], 1142.810)

    def test_summary_rows_pair_the_variants(self):
        rows = [
            dict(case="a", threads="single", gpu="off", prove_ms=100.0,
                 commit_ms=30.0, verify_ms=1.0, bytes=10, peak_mib=5.0),
            dict(case="a", threads="single", gpu="on", prove_ms=80.0,
                 commit_ms=10.0, verify_ms=1.0, bytes=10, peak_mib=7.0),
            dict(case="b", threads="single", gpu="off", prove_ms=1.0,
                 commit_ms=1.0, verify_ms=1.0, bytes=10, peak_mib=5.0),
        ]
        out = gpu_compare.summary_rows(rows)
        self.assertEqual(len(out), 1)
        self.assertAlmostEqual(out[0][4], 1.25)


if __name__ == "__main__":
    unittest.main()
