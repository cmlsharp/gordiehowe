#!/usr/bin/env python3
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

"""Tests of screen_run.py.

Usage: python3 analysis/screen_run_test.py

The run tests read the ROM run of fixtures/ (fixtures.py) with its own plan exports and the
targets it was screened at.
"""

import json
import re
import math
import pathlib
import shutil
import sys
import tempfile
import unittest

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))
import fixtures  # noqa: E402
import plan_rounds as pr  # noqa: E402
import screen_run as sr  # noqa: E402

RUN = fixtures.run(fixtures.ROM_RUN) / "narrow"
PLANS = RUN / "lean"
# The run's screen and the targets it was screened at.
SOUNDNESS = json.loads((RUN / "soundness.json").read_text())
TARGETS = {"narrow": SOUNDNESS["targets"]}


def screen(plans=PLANS):
    return sr.screen((RUN / "run.log").read_text(), TARGETS,
                     pr.load_plans(plans) if plans else None)


class Screen(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.plain = screen(None)
        cls.full = json.loads(json.dumps(screen()))

    def row(self, out, case):
        return next(r for r in out["cases"] if r["case"] == case)

    def test_reproduces_the_committed_screen(self):
        # The run was screened at the current targets; with its plans, every field of its
        # soundness.json is reproduced, apart from the models' prose descriptions.
        self.assertEqual(TARGETS["narrow"], sr.DEFAULT_TARGETS["narrow"])
        self.assertEqual(set(self.full["models"]), set(SOUNDNESS["models"]))
        strip = lambda d: {k: v for k, v in d.items() if k != "models"}
        self.assertEqual(strip(self.full), strip(SOUNDNESS))

    def test_without_plans(self):
        # Without plan exports every case is screened on its Ligero rounds only.
        self.assertEqual(len(self.plain["cases"]), len(SOUNDNESS["cases"]))
        for r in self.plain["cases"]:
            self.assertTrue(r["coverage"].startswith("Ligero rounds only"), r["case"])
            self.assertNotIn("kappa", r)

    def test_other_rounds(self):
        r = self.row(self.full, "gh-fn-native")
        self.assertEqual(r["coverage"], "every round")
        # LogUp at range.alpha:A binds, at the Lean's errorMax/2^140
        # (Applications/Falcon512/Native/ROMParams/RoundErrors.lean, its dyadic rounding).
        lean = 140 - math.log2(3586440187)
        self.assertAlmostEqual(r["other_rounds"]["phase2"], lean, 3)
        self.assertEqual(r["binding"], [None, "phase2"])
        self.assertEqual(r["bits"], r["other_rounds"]["phase2"])
        # GKR's largest round, its initial point: 2·40/q^9.
        self.assertAlmostEqual(r["other_rounds"]["A.gkr"], 9 * math.log2(12289) - math.log2(80), 6)
        # A's tableau fell back below the target (q^9 limits it); the phase passes as A's
        # binding round.
        self.assertLess(r["tableaux"]["A"]["target"], TARGETS["narrow"]["default"])
        self.assertEqual(r["tableaux"]["H"]["target"], TARGETS["narrow"]["default"])
        self.assertLess(r["bits"], r["ligero_bits"])
        self.assertTrue(r["passes"])

    def test_kappa(self):
        # Each challenge charged its own error: the Lean's charge is the per-round maximum.
        r = self.row(self.full, "gh-ml-native")
        self.assertTrue(r["passes"])
        self.assertEqual(r["kappa"]["lean"]["bits"], r["kappa"]["round_max"]["bits"])
        self.assertTrue(r["kappa"]["lean"]["meets_target"])
        self.assertNotIn("domain_sum", r["kappa"])

    def test_gkr_rounds(self):
        # Every GKR round of a covered case is at most 2·40/|K| (its initial point), and every
        # case passes.
        n = 0
        for r in self.full["cases"]:
            self.assertTrue(r["passes"], r["case"])
            for key, b in r.get("other_rounds", {}).items():
                if key.endswith(".gkr"):
                    lf = r["tableaux"][key.split(".")[0]]["field_log2"]
                    self.assertAlmostEqual(b, lf - math.log2(80), 6, (r["case"], key))
                    n += 1
        self.assertGreater(n, 0)

    def test_binding_rounds(self):
        # Falcon-512 emulated: A's column round binds; A's GKR round is 2·40/2^128.
        r = self.row(self.full, "gh-fn-emulated")
        self.assertEqual(r["binding"], ["A", "column"])
        self.assertAlmostEqual(r["other_rounds"]["A.gkr"], 128 - math.log2(80), 3)

    def test_ring_sizes_without_a_plan(self):
        # The run exports every ring size; without lean/ring-1024 that size has no plan.
        with tempfile.TemporaryDirectory() as d:
            plans = pathlib.Path(d) / "lean"
            shutil.copytree(PLANS, plans, ignore=shutil.ignore_patterns("ring-1024"))
            out = screen(plans)
        r = self.row(out, "gh-fn-ring-native-1024")
        self.assertTrue(r["coverage"].startswith("Ligero rounds only"))
        self.assertNotIn("kappa", r)
        self.assertEqual(self.row(self.full, "gh-fn-ring-native-1024")["coverage"],
                         "every round")

    def test_a_failing_other_round_fails_the_case(self):
        # Twice the LogUp needles in ML-DSA-44 emulated's A: phase 2 drops below the target
        # while every Ligero round still passes.
        plans = pr.load_plans(PLANS)
        prog = plans["mldsa-emulated-narrow"][0][1]
        for t in prog["tables"]:
            t["groups"] = [n * 2 for n in t["groups"]]
        out = sr.screen((RUN / "run.log").read_text(), TARGETS, plans)
        r = self.row(out, "gh-ml-emulated")
        target = TARGETS["narrow"]["default"]
        self.assertGreaterEqual(r["ligero_bits"], target)
        self.assertLess(r["bits"], target)
        self.assertEqual(r["binding"], (None, "phase2"))
        self.assertFalse(r["passes"])


class UntestedList(unittest.TestCase):
    """The untested masks' test round l/|F| at the Lean's l = listBound(N, 2k - 2, a)
    (MaskedConstraintList.listBound), as compiler/ligero_choice.h takes it."""

    def test_list_bound(self):
        a = sr.johnson_agreement(4060, 2 * 676 - 2)
        self.assertEqual(a, 2341)
        self.assertEqual(sr.list_bound(4060, 1350, a), 4060 * 992 // (2342 ** 2 - 4060 * 1350))
        self.assertEqual(sr.untested_l(4060, 676), 1016)
        self.assertLessEqual(sr.untested_l(4060, 676), 4060)
        # The Lean's hypotheses: a + 1 <= N and N d < (a + 1)^2.
        self.assertIsNone(sr.list_bound(10, 4, 1))
        self.assertEqual(sr.test_num(4060, 676, "split"), 1)
        self.assertEqual(sr.test_num(4060, 676, "untested"), 1016)


def relabel_plans(plans, old, new):
    """PLANS (plan_rounds.load_plans) with every configuration <config>-OLD renamed
    <config>-NEW, as an export at the profile NEW names it."""
    out = {}
    for cfg, entries in plans.items():
        if pr.config_profile(cfg) != old:
            continue
        name = pr.plan_config(cfg[:-len(old) - 1], new)
        out[name] = [({**plan, "head": {**plan["head"], "config": name}}, prog, path)
                     for plan, prog, path in entries]
    return out


class Profiles(unittest.TestCase):
    def test_profile_table(self):
        self.assertEqual(sr.DEFAULT_TARGETS["v2"], sr.DEFAULT_TARGETS["narrow"])
        self.assertEqual(sr.BASELINE_TARGETS["v2"], sr.BASELINE_TARGETS["narrow"])
        self.assertEqual(sr.DEFAULT_TARGETS["wide"], {"default": 236})
        self.assertEqual(pr.profile_base("narrow-fp128"), "narrow")
        self.assertEqual(pr.profile_base("v2"), "v2")
        self.assertEqual(sr.DEFAULT_TARGETS["v2q"], sr.DEFAULT_TARGETS["wide"])
        self.assertEqual(sr.BASELINE_TARGETS["v2q"], sr.BASELINE_TARGETS["wide"])
        self.assertEqual(pr.profile_base("v2q"), "v2q")
        # The V2 profiles hold their siblings' values, and their proofs end with the seal.
        # A V2 profile is its published sibling with the seal and with leaf salts of one or
        # two digests.
        self.assertEqual(pr.PROFILES["v2q"], {**pr.PROFILES["wide"], "seal": True,
                                              "leaf_salt_digests": (1, 2),
                                              "second_batching": True})
        self.assertEqual(pr.PROFILES["v2"], {**pr.PROFILES["narrow"], "seal": True,
                                             "leaf_salt_digests": (1, 2),
                                             "second_batching": True})
        self.assertFalse(pr.PROFILES["wide"]["second_batching"] or
                         pr.PROFILES["narrow"]["second_batching"])
        self.assertEqual(pr.PROFILES["wide"]["leaf_salt_digests"], (2,))
        self.assertEqual(pr.PROFILES["narrow"]["leaf_salt_digests"], (2,))
        self.assertFalse(pr.PROFILES["wide"]["seal"] or pr.PROFILES["narrow"]["seal"])
        self.assertFalse(pr.profile_spec("narrow-fp128")["seal"])
        with self.assertRaises(SystemExit):
            pr.profile_base("other")
        self.assertEqual(pr.config_profile("mldsa-emulated-narrow"), "narrow")
        self.assertEqual(pr.config_profile("mldsa-emulated-v2"), "v2")
        self.assertEqual(pr.config_profile("mldsa-emulated-v2q"), "v2q")
        self.assertEqual(pr.config_profile("falcon-emulated-v2q"), "v2q")
        self.assertEqual(pr.config_profile("rsa-fp128_auto_t11_m3_2048_batched-narrow-fp128"),
                         "narrow-fp128")
        self.assertEqual(pr.config_profile("falcon-native-wide"), "wide")
        self.assertIsNone(pr.config_profile("toy"))

    def test_v2_run_reproduces_the_rom_screen(self):
        # The ROM run relabelled as a run at the V2 parameters (its PQ_FIELD_PROFILE line, its
        # PQ_PARAMS records and its plans' configuration names): at this stage the V2
        # parameters are the ROM parameters, so the screen is the ROM run's but for the label.
        log = (RUN / "run.log").read_text()
        v2_log, n = re.subn(r"^PQ_FIELD_PROFILE narrow$", "PQ_FIELD_PROFILE v2", log, flags=re.M)
        self.assertEqual(n, 1)
        v2_log = v2_log.replace('"profile":"narrow"', '"profile":"v2"')
        plans = pr.load_plans(PLANS)
        rom = json.loads(json.dumps(sr.screen(log, sr.DEFAULT_TARGETS, plans)))
        v2 = sr.screen(v2_log, sr.DEFAULT_TARGETS, relabel_plans(plans, "narrow", "v2"),
                       expect_profile="v2")
        self.assertEqual(v2["profile"], "v2")
        self.assertEqual(rom["profile"], "narrow")
        self.assertTrue(any(c["coverage"] == "every round" for c in v2["cases"]))
        # The configuration names (<config>-v2) and the profile aside, the same screen.
        v2 = json.loads(json.dumps(v2).replace("-v2", "-narrow"))
        v2["profile"] = "narrow"
        self.assertEqual(v2, rom)

    def test_profile_mismatch(self):
        with self.assertRaises(SystemExit):
            sr.screen((RUN / "run.log").read_text(), sr.DEFAULT_TARGETS, None,
                      expect_profile="v2")
        with self.assertRaises(SystemExit):
            sr.screen("PQ_FIELD_PROFILE other\n", sr.DEFAULT_TARGETS)


if __name__ == "__main__":
    unittest.main()
