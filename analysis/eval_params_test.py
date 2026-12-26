#!/usr/bin/env python3
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

"""Tests of eval_params.py and plan_rounds.py.

Usage: python3 analysis/eval_params_test.py

The run tests read the ROM run of fixtures/ (fixtures.py) with its own plan exports; the other
tests read the plan exports of formal/GordieHoweCerts/Generated, which the Lean's configurations are
stated at, and the Lean's figures in formal/GordieHoweCerts/Applications.
"""

import gzip
import json
import math
import re
import pathlib
import shutil
import sys
import tempfile
import unittest
from fractions import Fraction

HERE = pathlib.Path(__file__).resolve().parent
ROOT = HERE.parent
sys.path.insert(0, str(HERE))
import eval_params as ep  # noqa: E402
import fixtures  # noqa: E402
import plan_rounds as pr  # noqa: E402

PLANS = ROOT / "formal/GordieHoweCerts/Generated"
APPLICATIONS = ROOT / "formal/GordieHoweCerts/Applications"
# The ROM run's results directory and its plan exports (lean/: the default ring size, 256
# members; lean/ring-64/ and lean/ring-1024/ the others).
RUN = fixtures.run(fixtures.ROM_RUN) / "narrow"
RUN_PLANS = RUN / "lean"
# The run's own evaluation (eval_params.py --fork-join at the run).
RUN_EVAL = json.loads((RUN / "eval_params.json").read_text())
P_GOLD = 2 ** 64 - 2 ** 32 + 1
# The Lean configurations, by the module path of each under APPLICATIONS.
LEAN_MODULES = {"falcon-native": "Falcon512/Native", "falcon-ring-carrier": "Falcon512/Ring/Carrier",
                "falcon-ring-native": "Falcon512/Ring/Native", "mldsa-emulated": "MLDSA44/Emulated",
                "mldsa-native": "MLDSA44/Native"}


def paths(cfg, plans=PLANS, _index={}):
    """The (plan, program) paths of configuration CFG's export in PLANS, outside ring-<R>/."""
    if plans not in _index:
        _index[plans] = {}
        for plan, prog in pr.plan_files(plans):
            if plan.relative_to(plans).parts[0].startswith("ring-"):
                continue
            m = re.search(r'^    config := "([^"]+)"', pr.read_lean(plan), re.M)
            _index[plans][m.group(1)] = (plan, prog)
    return _index[plans][cfg]


def load(cfg, plans=PLANS):
    plan, prog = paths(cfg, plans)
    return pr.parse_plan(pr.read_lean(plan)), pr.parse_program(pr.read_lean(prog))


def without_ring(plans, size, dest):
    """A copy of the plan exports PLANS in DEST without lean/ring-SIZE."""
    shutil.copytree(plans, dest, ignore=shutil.ignore_patterns(f"ring-{size}"))
    return dest


def lean_source_figures(cfg, profile):
    """(errorMax, errorExp, kq, U, k, rounds) of configuration CFG at PROFILE as the Lean states
    them: the numerals of `figures_eq` in the configuration's generated Figures.lean."""
    name = f"{cfg}-{profile}"
    for fig in sorted(ROOT.glob("formal/*/Generated/**/Figures.lean")):
        text = fig.read_text()
        plan = fig.with_name("Plan.lean")
        if not plan.exists() or f'config := "{name}"' not in plan.read_text():
            continue
        m = re.search(r"theorem figures_eq : figures =\s*⟨([\d,\s]+?)(?:,\s*[a-z.][^⟩]*)?⟩", text)
        rounds, _, _, kq, _, U, k, a, E, _, _, _ = (int(x) for x in m.group(1).split(","))
        return a, E, kq, U, k, rounds
    raise KeyError(name)


class BitSecurity(unittest.TestCase):
    def test_linear_error(self):
        # err(t) = t 2^-10: t/err = 2^10 for every t.
        lam, _ = ep.bit_security(lambda x: x - 10)
        self.assertAlmostEqual(lam, 10, places=6)

    def test_capped_error(self):
        # err(t) = t^2 2^-20 reaches 1 at t = 2^10, where log2 t = 10 is the minimum.
        lam, x = ep.bit_security(lambda x: 2 * x - 20)
        self.assertAlmostEqual(lam, 10, places=6)
        self.assertAlmostEqual(x, 10, places=6)

    def test_lean_figures_are_the_lean_source(self):
        # LEAN_FIGURES is (errorMax, errorExp, kq, U, k) of each configuration as the Lean
        # states it.
        for name, figs in ep.LEAN_FIGURES.items():
            cfg, profile = name.rsplit("-", 1)
            self.assertEqual(figs, lean_source_figures(cfg, profile)[:5], name)

    def test_lean_figures(self):
        # The Lean-certified figures (LEAN_FIGURES at FiguresAt.lean's formulas).
        got = ep.lean_figures()
        for cfg, model, lam in (
                ("mldsa-emulated-narrow", "rom", 101.36), ("mldsa-emulated-narrow", "zk", 96.46),
                ("mldsa-emulated-wide", "qrom", 116.87), ("mldsa-emulated-wide", "zk", 160.20),
                ("falcon-native-narrow", "rom", 95.55), ("falcon-native-narrow", "zk", 96.63),
                ("falcon-native-wide", "qrom", 116.87), ("falcon-native-wide", "zk", 160.16),
                ("falcon-ring-native-narrow", "rom", 96.54),
                ("falcon-ring-native-wide", "qrom", 116.91)):
            self.assertAlmostEqual(got[cfg][model]["lambda"], lam, delta=0.006, msg=(cfg, model))


class PlanRounds(unittest.TestCase):
    """The ROM run's plan exports (RUN_PLANS)."""

    def test_mldsa_emulated_narrow(self):
        plan, prog = load("mldsa-emulated-narrow", RUN_PLANS)
        phases, _ = pr.phase_errors(prog, plan["degree"])
        # The Lean's phase errors (Applications/MLDSA44/Emulated/ROMParams/RoundErrors.lean): the
        # source challenges 264 and 295 over 2^128 at the first phase with the MAC's 52, LogUp's
        # 15492/(p^2 - 645) at the second.
        self.assertEqual(phases[1], Fraction(264 + 295 + 52, 2 ** 128))
        self.assertEqual(phases[2], Fraction(15492, P_GOLD ** 2 - 645))
        names = [n for n, _ in prog["domains"]]
        H = pr.domain_ip(prog, plan["domains"]["H"], names.index("H"))
        # GKR summed (lem:gkr(1)) at m_0 <= 40, 15 layers, w = ceil(log2 68282) = 17:
        # 2·40 + 2·15 + 5·15·17 + 1 = 1386.
        self.assertEqual(H["gkr"], Fraction(1386, 2 ** 128))

    def test_falcon_native_narrow(self):
        plan, prog = load("falcon-native-narrow", RUN_PLANS)
        phases, _ = pr.phase_errors(prog, plan["degree"])
        F = 12289 ** 9
        # The source challenges' 717 over 2^128 at the first phase (the Lean's sourceErrors,
        # Generated/Falcon512/Native/ROMParams/Figures.lean: HashToPoint's K = 717 since
        # 18d5878d3) with the MAC's 64, LogUp's 16448/(q^9 - 189) at the second.
        self.assertEqual(phases[1], Fraction(717 + 64, 2 ** 128))
        self.assertEqual(phases[2], Fraction(16448, F - 189))
        names = [n for n, _ in prog["domains"]]
        # The relative domain: no combinations (aIpError_le), and GKR summed at 16 layers,
        # w = ceil(log2 89265) = 17: 2·40 + 2·16 + 5·16·17 + 1 = 1473.
        A = pr.domain_ip(prog, dict(plan["domains"]["A"], edges=0), names.index("A"))
        self.assertEqual(A["gkr"], Fraction(1473, F))
        self.assertNotIn("combinations", A)

    def test_program_from_plan(self):
        # The plan alone gives every program's phase and masked-IP errors.
        n = 0
        for f, g in pr.plan_files(PLANS):
            text = pr.read_lean(f)
            rel = str(f.relative_to(PLANS))
            plan, a = pr.parse_plan(text), pr.parse_program(pr.read_lean(g))
            b = pr.program_from_plan(text)
            self.assertEqual(pr.phase_errors(a, plan["degree"])[0],
                             pr.phase_errors(b, plan["degree"])[0], rel)
            for i, (name, _) in enumerate(a["domains"]):
                j = [x for x, _ in b["domains"]].index(name)
                self.assertEqual(pr.domain_ip(a, plan["domains"][name], i),
                                 pr.domain_ip(b, plan["domains"][name], j), (rel, name))
            n += 1
        # The checked-in set (scripts/regenerate_exports.py): 8 constructions at both
        # parameter sets, the ECDSA mDL, the post-quantum mDL at both, RSA (one field,
        # Goldilocks2, its one RSA_CONFIG) and the 12 SHA-256 and SHA3-256 systems (SHA3-256
        # 1 KiB at both parameter sets): 16 + 1 + 2 + 1 + 12, and the V2 exports: the emulated
        # Falcon-512 and the emulated and native ML-DSA-44 at both V2 parameter sets, and the
        # ML-DSA-44 rings at both with the sources they own: 6 + 9.
        self.assertEqual(n, 32 + 15)

    def test_flat_and_compressed_exports(self):
        # plan_files also reads the flat layout <Name>.lean with <Name>Program.lean (the
        # checked-in plans-sha256-17/) and gzip-compressed exports, which run_bench.sh no longer
        # writes: the run's SHA-256 export in both forms loads as in the nested layout.
        plan, prog = paths("sha256-batched-8-narrow", RUN_PLANS)
        want = pr.load_plans(plan.parent)
        for ext, pack in ((".lean", bytes), (".lean.gz", gzip.compress)):
            with tempfile.TemporaryDirectory() as d:
                d = pathlib.Path(d)
                (d / f"Sha256Batched8Narrow{ext}").write_bytes(pack(plan.read_bytes()))
                (d / f"Sha256Batched8NarrowProgram{ext}").write_bytes(pack(prog.read_bytes()))
                self.assertEqual([(p.name, q.name) for p, q in pr.plan_files(d)],
                                 [(f"Sha256Batched8Narrow{ext}",
                                   f"Sha256Batched8NarrowProgram{ext}")])
                got = pr.load_plans(d)
            self.assertEqual(list(got), list(want), ext)
            for cfg in want:
                self.assertEqual([x[:2] for x in got[cfg]], [x[:2] for x in want[cfg]], (ext, cfg))

    def test_mismatch(self):
        # lean/ holds the rings at 256 members, lean/ring-64/ at 64: each matches its own size's
        # params.json records and not the other's.
        rec = json.loads((RUN / "params.json").read_text())

        def by(size):
            return {e["half"]: e for e in rec if e["case"] == f"gh-fn-ring-native-{size}"}
        plan, _ = load("falcon-ring-native-narrow", RUN_PLANS)
        self.assertIsNone(pr.plan_mismatch(plan, by(256)))
        self.assertIn("wires", pr.plan_mismatch(plan, by(64)))
        plan, _ = load("falcon-ring-native-narrow", RUN_PLANS / "ring-64")
        self.assertIsNone(pr.plan_mismatch(plan, by(64)))
        self.assertIn("wires", pr.plan_mismatch(plan, by(256)))


class GkrErrors(unittest.TestCase):
    """Each GKR round charged its own error (paper lem:gkr(1); plan_rounds.gkr_errors)."""

    def test_sha256_rom_by_hand(self):
        # SHA-256 at 8 blocks, ROM parameters: one layer, 16255 wires and inputs,
        # over GF(2^128). w = ceil(log2 16255) = 14, m_0 <= 40.
        F = 2 ** 128
        g = pr.gkr_errors(F, 1, 16255, 16255)
        self.assertEqual((g["w"], g["m0"], g["layers"]), (14, 40, 1))
        self.assertEqual(g["initial"], Fraction(80, F))
        self.assertEqual(g["layer"], Fraction(2, F))
        self.assertEqual(g["sumcheck_even"], Fraction(3, F))
        self.assertEqual(g["sumcheck_odd"], Fraction(2, F))
        self.assertEqual(g["input"], Fraction(1, F))
        self.assertEqual(g["round_max"], Fraction(80, F))
        # 2·40 + 2·1 + 5·1·14 + 1 = 153.
        self.assertEqual(g["sum"], Fraction(153, F))

    def test_width(self):
        # w = ceil(log2 max(wires, inputs)), at least 1.
        self.assertEqual(pr.gkr_width(3, 65536, 100), 16)
        self.assertEqual(pr.gkr_width(3, 65537, 100), 17)
        self.assertEqual(pr.gkr_width(3, 100, 70000), 17)
        self.assertEqual(pr.gkr_width(1, 1, 1), 1)
        with self.assertRaises(ValueError):
            pr.gkr_width(0, 10, 10)
        with self.assertRaises(ValueError):
            pr.gkr_errors(2 ** 128, 2, 2 ** 40 + 1, 1)
        # A circuit with m_0 = 1 is charged 3/|K| per round (the even sumcheck rounds).
        self.assertEqual(pr.gkr_errors(2 ** 128, 2, 8, 8, m0=1)["round_max"],
                         Fraction(3, 2 ** 128))

    def test_case_charges_each_round(self):
        # MldsaEmulatedNarrow: H's and A's largest GKR round is 80/|K| at the plan's shape, the
        # Lean's charge max(3, 2 gkrWidth)/|K|; ip records GKR's summed errors apart. No charge
        # adds one round's error to another's.
        plan, prog = load("mldsa-emulated-narrow")
        lig = {n: dict(F=d["F"], masking="split", commit=Fraction(0), test=Fraction(0),
                       column=Fraction(0), subfield=Fraction(0))
               for n, d in plan["domains"].items()}
        errs = pr.case_errors(plan, prog, lig)
        for n in ("H", "A"):
            F = plan["domains"][n]["F"]
            self.assertEqual(errs["rounds"][f"{n}.gkr"], Fraction(80, F))
            i = [m for m, _ in prog["domains"]].index(n)
            circs = [c for c in prog["circuits"] if c["domain"] == i]
            w = max(ep.clog2(max(c["wires"], c["inputCount"])) for c in circs)
            self.assertEqual(errs["lean"][f"{n}.gkr"], Fraction(max(3, 2 * w), F))
            self.assertEqual(errs["lean"][f"{n}.column"], Fraction(0))
        self.assertNotIn("domain_sum", errs)
        self.assertEqual(errs["domains"]["H"]["ip"]["gkr"], Fraction(1386, 2 ** 128))

    def test_comparison_rounds(self):
        # comparison_rounds.py on SHA-256 at 8 blocks (the run's plan export and run.log): the
        # run's record matches the plan, and its A, B and rounds are eval_params.py's at the run.
        import comparison_rounds as cr
        row = cr.evaluate(paths("sha256-batched-8-narrow", RUN_PLANS)[0],
                          cr.run_records((RUN / "run.log").read_text()))
        self.assertTrue(row["run_record_matches_plan"])
        want = next(c for c in RUN_EVAL["cases"] if c["case"] == "sha256-batched")
        H = want["domains"]["H"]
        self.assertEqual((row["tableaux"]["H"]["A"], row["tableaux"]["H"]["B"]), (H["A"], H["B"]))
        self.assertEqual(row["round_max"]["binding"], want["kappa"]["round_max"]["binding"])
        self.assertEqual(row["round_max"]["bits"], want["kappa"]["round_max"]["bits"])
        self.assertEqual(row["rounds"]["H.commit"], H["commit_bits"])
        for key, bits in {**H["ip_bits"], **H["cp_bits"]}.items():
            if f"H.{key}" in row["rounds"]:
                self.assertEqual(row["rounds"][f"H.{key}"], bits, key)


class Completeness(unittest.TestCase):
    def test_key_collision_only(self):
        c = ep.completeness(2 ** 11 + 1, 32, None)
        # (n choose 2) = 2^10 (2^11 + 1): log2 about 21.0007 - 256.
        self.assertAlmostEqual(c["key_collision_log2"], 21.0007 - 256, 3)
        self.assertIsNone(c["log2"])

    def test_fsstat(self):
        import fs_budget as fb
        with tempfile.TemporaryDirectory() as d:
            pre = pathlib.Path(d) / "x"
            # Two transcripts; the second reads more at a point of a 4096-byte stream; a
            # multi-threaded copy is skipped.
            (pathlib.Path(d) / "x.1").write_text(
                "FSSTAT id=1 k=32 budget=4000 extra=96 read=64 threads=single calls=2:32,\n"
                "FSSTAT id=2 k=32 budget=4000 extra=96 read=1600 threads=single calls=16:100,\n"
                "FSSTAT id=2 k=32 budget=4000 extra=96 read=99999 threads=multi calls=2:9999,\n")
            s = fb.fsstat_summary(str(pre))
            self.assertEqual(s["transcripts"], 2)
            self.assertAlmostEqual(s["log2_overrun"], fb.log2_tail({16: 100}, 4096), 9)
            c = ep.completeness(1000, 32, s)
            self.assertAlmostEqual(c["log2"], ep.lse2(c["key_collision_log2"],
                                                       s["log2_overrun"]), 3)


class LogSystems(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        hashes = json.loads((RUN / "hashes.json").read_text())
        cls.got = {(key, prof): (recs, AB) for key, prof, recs, AB in
                   ep.log_systems(RUN, hashes)}

    def test_rsa_and_pq_mdoc(self):
        # Each RSA domain's tableau and compile-report A and B are the run's evaluation's.
        cases = {c["case"]: c for c in RUN_EVAL["cases"]}
        for key, prof in (("rsa-auto_t9_m2_2048_batched", "narrow"),
                          ("rsa-fp128_auto_t11_m3_2048_batched", "narrow-fp128")):
            recs, AB = self.got[(key, prof)]
            self.assertEqual(set(recs), {"A", "H"})
            for d, dom in cases[key]["domains"].items():
                self.assertEqual(recs[d]["half_params"]["ligero"]["N"], dom["N"], (key, d))
                self.assertEqual(AB[d], (dom["A"], dom["B"]), (key, d))
        recs, AB = self.got[("pq-mdoc-goldilocks-1", "narrow")]
        self.assertEqual(set(recs), {"A", "H"})
        self.assertEqual(AB, {})

    def test_default_groups(self):
        # run_bench.sh's default groups, which the run ran: RSA at 2 KB only, the post-quantum
        # mDL at 1 attribute.
        got = {key for key, _ in self.got}
        self.assertEqual({k for k in got if k.startswith("rsa-")},
                         {"rsa-auto_t9_m2_2048_batched", "rsa-fp128_auto_t11_m3_2048_batched"})
        self.assertEqual({k for k in got if k.startswith("pq-mdoc-") and not k.endswith("-1")},
                         set())
        self.assertIn("pq-mdoc-goldilocks-1", got)

    def test_ldt_reps_from_rows(self):
        # The RSA plan lines carry no ldt_reps; the rows give it, as the RSA compile report
        # prints it for each tableau (N, k). The post-quantum mDL plan lines carry it: 2 for both
        # Goldilocks domains, 1 for A in the F_q arm.
        text = (RUN / "rsa.log").read_text()
        report = {(int(n), int(k)): int(r) for n, k, r in re.findall(
            r"ligero list radius: \(N, k\)=\((\d+), (\d+)\) .* ldt_reps=(\d+)", text)}

        def reps(key, prof):
            return {d: r["half_params"]["ligero"]["ldt_reps"]
                    for d, r in self.got[(key, prof)][0].items()}
        for key, prof in (("rsa-auto_t9_m2_2048_batched", "narrow"),
                          ("rsa-fp128_auto_t11_m3_2048_batched", "narrow-fp128")):
            recs = self.got[(key, prof)][0]
            for d, r in recs.items():
                lig = r["half_params"]["ligero"]
                self.assertNotIn("A", lig)
                self.assertEqual(lig["ldt_reps"], report[(lig["N"], lig["k"])], (key, d))
        self.assertEqual(reps("rsa-auto_t9_m2_2048_batched", "narrow"), {"A": 2, "H": 2})
        self.assertEqual(reps("pq-mdoc-goldilocks-1", "narrow"), {"A": 2, "H": 2})
        self.assertEqual(reps("pq-mdoc-fq-1", "narrow"), {"A": 1, "H": 2})
        found = pr.find_plan(pr.load_plans(RUN_PLANS), "pq-mdoc-goldilocks-1-narrow",
                             self.got[("pq-mdoc-goldilocks-1", "narrow")][0])
        self.assertNotIsInstance(found, str)


class Run(unittest.TestCase):
    """The ROM run at its own plan exports (RUN/lean), with the fork-join figures."""

    # The run's case of each Lean configuration (the rings at 64 members, as the Lean's).
    CASES = {"falcon-native": "gh-fn-native", "falcon-ring-carrier": "gh-fn-ring-carrier-64",
             "falcon-ring-native": "gh-fn-ring-native-64", "mldsa-emulated": "gh-ml-emulated",
             "mldsa-native": "gh-ml-native"}

    @classmethod
    def setUpClass(cls):
        cls.out = json.loads(json.dumps(ep.evaluate(RUN, fork_join=True)))
        cls.cases = {r["case"]: r for r in cls.out["cases"]}

    def test_reproduces_the_run(self):
        # Every field of the run's eval_params.json but lean_figures (LEAN_FIGURES, not the
        # run's) and the headline kq and its ROM and QROM figures: the run's script left the
        # branch digests out of the headline kq, so the headline kq is the run's fork-join kq.
        # The designed bounds (each row's "designed") are figures the run's script did not
        # have; every figure it had is unchanged.
        kq_fields = ("kq", "rom", "qrom", "designed")
        def rest(out):
            return {k: (v if k != "cases" else
                        [{f: x for f, x in r.items() if f not in kq_fields} for r in v])
                    for k, v in out.items() if k != "lean_figures"}
        self.assertEqual(rest(self.out), rest(RUN_EVAL))
        for r, old in zip(self.out["cases"], RUN_EVAL["cases"]):
            self.assertEqual(r["kq"], old["fork_join"]["kq"], r["case"])
            self.assertEqual(r["kq"], r["fork_join"]["kq"], r["case"])

    def test_kq_is_the_lean(self):
        # The headline kq is each configuration's kq (Configuration.GrantedFacts.kq_ge).
        for cfg, case in self.CASES.items():
            _, _, kq, _, _, _ = lean_source_figures(cfg, "narrow")
            self.assertEqual(self.cases[case]["kq"], kq, cfg)

    def test_kappa_matches_the_lean(self):
        # kappa is the per-round maximum, and the Lean's errorMax/2^E within its dyadic rounding.
        for cfg, case in self.CASES.items():
            a, E = ep.LEAN_FIGURES[f"{cfg}-narrow"][:2]
            lean = E - ep.log2f(Fraction(a))
            k = self.cases[case]["kappa"]
            self.assertEqual(k["lean"]["bits"], k["round_max"]["bits"], cfg)
            self.assertGreaterEqual(k["lean"]["bits"], lean - 1e-4, cfg)
            self.assertLess(k["lean"]["bits"], lean + 0.003, cfg)

    def test_fork_join_is_the_lean(self):
        # n is forkFigures' rounds, the fork-join kq its kq, and the fork-join ROM figure the
        # Lean-certified one (lean_figures).
        figs = ep.lean_figures()
        for cfg, case in self.CASES.items():
            r = self.cases[case]
            _, _, kq, U, _, rounds = lean_source_figures(cfg, "narrow")
            self.assertEqual((r["n"], r["fork_join"]["kq"], r["U"]), (rounds, kq, U), cfg)
            self.assertEqual(r["fork_join"]["rom"]["lambda"],
                             figs[f"{cfg}-narrow"]["rom"]["lambda"], cfg)

    def test_split_charges(self):
        # ML-DSA-44 emulated: LogUp's phase binds (RoundErrors.lean's errorMax).
        self.assertEqual(self.cases["gh-ml-emulated"]["kappa"]["lean"]["binding"], "phase2")

    def test_skips_other_ring_sizes(self):
        # The run exports every ring size of the rings it exports (Falcon-512 and ML-DSA-44);
        # without lean/ring-1024 that size has no plan.
        with tempfile.TemporaryDirectory() as d:
            plans = without_ring(RUN_PLANS, 1024, pathlib.Path(d) / "lean")
            out = ep.evaluate(RUN, plans)
        self.assertIn("gh-ml-ring-native-1024", out["skipped"])
        self.assertNotIn("gh-ml-ring-native-64", out["skipped"])
        # The run also times the rings at ML-DSA-65 and -87 and Falcon-1024, which it does not
        # export at any size: those are skipped for that reason only, and no ring case of an
        # exported configuration is skipped.
        exported = {re.search(r'^    config := "([^"]+)"', pr.read_lean(plan), re.M).group(1)
                    for plan, _ in pr.plan_files(RUN_PLANS)}
        for k, why in self.out["skipped"].items():
            if "-ring-" not in k:
                continue
            m = re.fullmatch(r"no plan export for (\S+)", why)
            self.assertIsNotNone(m, (k, why))
            self.assertNotIn(m.group(1), exported, k)

    def test_hash_outside_the_setting(self):
        with tempfile.TemporaryDirectory() as d:
            d = pathlib.Path(d)
            for f in ("manifest.txt", "hashes.json", "soundness.json"):
                shutil.copy(RUN / f, d / f)
            rec = json.loads((RUN / "params.json").read_text())
            for e in rec:
                e["hash"] = dict(e["hash"], leaf_salt_bytes=32)
            (d / "params.json").write_text(json.dumps(rec))
            (d / "hashes.json").write_text(json.dumps({"systems": []}))
            with self.assertRaises(SystemExit):
                ep.evaluate(d, RUN_PLANS)


class ForkRounds(unittest.TestCase):
    """n_bound is the Lean's forkRoundsTotal (Plan/ForkFigures.lean), which each configuration's
    forkFigures certifies by decide at the plan exports of formal/GordieHoweCerts/Generated."""

    # forkFigures' rounds figure per configuration.
    LEAN_ROUNDS = {"falcon-native-narrow": 2357, "falcon-native-wide": 2315,
                   "falcon-ring-carrier-narrow": 955, "falcon-ring-carrier-wide": 955,
                   "falcon-ring-native-narrow": 1080, "falcon-ring-native-wide": 1038,
                   "mldsa-emulated-narrow": 2333, "mldsa-emulated-wide": 2333,
                   "mldsa-native-narrow": 2269, "mldsa-native-wide": 2269}

    def test_mldsa_emulated_narrow(self):
        # 2333 = 9 + (35 + 1185) for A + (53 + 1051) for H: 1 + 2*2 domains + 2*2 phases; A's
        # batch 2*12 + 5, one circuit, one packing edge 2*1 + 3, its circuit (2 + 4*18)*16 + 1
        # (clog2 max(133552, 25872) = 18); H's batch 2*15 + 5 and its bit-index sumcheck 2*4,
        # one circuit, three edges 2*3 + 3, its circuit
        # (2 + 4*17)*15 + 1 (clog2 max(68282, 36914) = 17).
        plan, prog = load("mldsa-emulated-narrow")
        names = [n for n, _ in prog["domains"]]
        self.assertEqual(prog["phases"], 2)
        self.assertEqual(ep.fork_rounds_at(prog, plan["domains"], names.index("A")), 35 + 1185)
        self.assertEqual(ep.fork_rounds_at(prog, plan["domains"], names.index("H")), 53 + 1051)
        self.assertEqual(ep.n_bound(prog, plan["domains"]), 2333)

    def test_lean_rounds(self):
        for name, rounds in self.LEAN_ROUNDS.items():
            cfg, profile = name.rsplit("-", 1)
            self.assertEqual(lean_source_figures(cfg, profile)[5], rounds, name)
            plan, prog = load(name)
            self.assertEqual(ep.n_bound(prog, plan["domains"]), rounds, name)

    def test_from_plan(self):
        # The counts rebuilt from the plan alone (program_from_plan) give the same n.
        for name in self.LEAN_ROUNDS:
            plan, prog = load(name)
            rebuilt = pr.program_from_plan(paths(name)[0].read_text())
            self.assertEqual(ep.n_bound(rebuilt, plan["domains"]),
                             ep.n_bound(prog, plan["domains"]), name)

    def test_merged_batch(self):
        # A merged batch (gamma := some j) has 2 n + 6 rounds, one more than an unmerged one.
        plan, prog = load("mldsa-emulated-narrow")
        merged = dict(prog, batches=[dict(b, merged=True) for b in prog["batches"]])
        self.assertEqual(ep.n_bound(merged, plan["domains"]),
                         ep.n_bound(prog, plan["domains"]) + len(prog["batches"]))
        self.assertTrue(pr._merged('{ name := "b", rounds := 3, gamma := some 4 }'))
        self.assertFalse(pr._merged('{ name := "b", rounds := 3, parts := [1] }'))

    def test_clog2(self):
        self.assertEqual([ep.clog2(n) for n in (0, 1, 2, 3, 4, 5, 131072, 131073)],
                         [0, 0, 1, 2, 2, 3, 17, 18])


class V2Profile(unittest.TestCase):
    """The V2 parameters hold the ROM parameters' values: a run at them evaluates as the ROM
    run does."""

    def test_profile_values(self):
        self.assertEqual(ep.target_of("v2"), ep.target_of("narrow"))
        self.assertEqual(ep.target_of("narrow-fp128"), 113.5)
        self.assertEqual(ep.target_of("wide"), 236)
        self.assertEqual(ep.target_of("v2q"), ep.target_of("wide"))
        self.assertEqual(ep.plan_profile({"head": {"config": "mldsa-emulated-v2"}}), "v2")
        self.assertEqual(ep.plan_profile({"head": {"config": "mldsa-emulated-v2q"}}), "v2q")
        self.assertEqual(ep.plan_profile({"head": {"config": "rsa-x-narrow-fp128"}}),
                         "narrow-fp128")
        with self.assertRaises(SystemExit):
            ep.target_of("other")

    def test_v2_run_reproduces_the_rom_evaluation(self):
        # The ROM run's directory with its profile relabelled v2 in every file the evaluation
        # reads (the manifest, the records, the logs and the plans' configuration names; the
        # RSA system's narrow-fp128 arm becomes v2-fp128, a variant of v2).
        import tempfile
        with tempfile.TemporaryDirectory() as tmp:
            out = pathlib.Path(tmp) / "v2"
            for src in sorted(RUN.rglob("*")):
                dst = out / src.relative_to(RUN)
                if src.is_dir():
                    dst.mkdir(parents=True, exist_ok=True)
                    continue
                dst.parent.mkdir(parents=True, exist_ok=True)
                if src.suffix == ".gz":
                    with gzip.open(src, "rt") as f:
                        text = f.read()
                    with gzip.open(dst, "wt") as f:
                        f.write(text.replace("narrow", "v2"))
                else:
                    try:
                        dst.write_text(src.read_text().replace("narrow", "v2"))
                    except UnicodeDecodeError:
                        shutil.copyfile(src, dst)
            rom = ep.evaluate(RUN, fork_join=True)
            v2 = ep.evaluate(out, fork_join=True, expect_profile="v2")
            with self.assertRaises(SystemExit):
                ep.evaluate(out, fork_join=True, expect_profile="narrow")
        self.assertEqual(v2["profile"], "v2")
        self.assertEqual(v2["headline_model"], "rom")
        self.assertGreater(len(v2["cases"]), 0)
        # The Lean figures are the repository's, at every parameter set, whatever the run.
        self.assertEqual(v2.pop("lean_figures"), rom.pop("lean_figures"))
        v2 = json.loads(json.dumps(v2).replace("v2", "narrow"))
        rom = json.loads(json.dumps(rom))
        # The V2 parameters' proofs end with the seal: the designed bounds have the seal's
        # figure there and not at the ROM parameters; everything else is the ROM run's.
        for a, b in zip(v2["cases"], rom["cases"]):
            da, db = a.pop("designed"), b.pop("designed")
            self.assertTrue(da["seal"])
            self.assertFalse(db["seal"])
            self.assertIsNone(db["sealed_rom"])
            self.assertIsNone(db["fork_join"]["sealed_rom"])
            self.assertIsNone(db["seal_term_log2"])
            self.assertIsNotNone(da["sealed_rom"])
            for key in ("S_bits", "S_over_kappa", "domains", "typed_rom"):
                self.assertEqual(da[key], db[key], (a["case"], key))
            self.assertEqual(da["fork_join"]["typed_rom"], db["fork_join"]["typed_rom"])
            # The seal's figure is the per-round bound: kappa's bits, less the rounding of
            # the minimum's search, and at least the typed figure.
            kappa = a["kappa"]["lean"]["bits"]
            for d in (da, da["fork_join"]):
                self.assertLessEqual(d["sealed_rom"]["lambda"], kappa + 1e-9, a["case"])
                self.assertGreater(d["sealed_rom"]["lambda"], kappa - 0.01, a["case"])
                self.assertGreaterEqual(d["sealed_rom"]["lambda"], d["typed_rom"]["lambda"])
        self.assertEqual(v2, rom)


class LeafSalts(unittest.TestCase):
    """The zero-knowledge entry by the leaf salts' length: the Lean's at two digests, the
    designed one (a term in the adversary's hash queries) at one."""

    def test_two_digests_is_the_lean_form(self):
        for k, U in ((32, 12000), (48, 20000)):
            a, b = ep.Model(-100.0, 1, U, k), ep.Model(-100.0, 1, U, k, leaf_salt=2 * k)
            for x in (0, 10, 60, 120):
                self.assertEqual(a.zk(x), b.zk(x))
            self.assertNotIn("zk_quantum_leaf", ep.figures(b))
            self.assertNotIn("designed", ep.figures(b)["zk"])

    def test_one_digest_by_hand(self):
        Q = ep.Q_REQ
        for k, U in ((32, 12000), (48, 20000)):
            m = ep.Model(-100.0, 1, U, k, leaf_salt=k)
            for x in (0, 7, 40, 100):
                t = Fraction(2) ** x
                base = (4 * t / Fraction(2) ** (4 * k) + Fraction(Q, 2 ** (8 * k))
                        + Fraction(ep.MAX_ROUNDS ** 2, 2 ** (8 * k)) + Fraction(1, 2 ** 256))
                self.assertAlmostEqual(
                    m.zk(x), ep.log2f(Q * (base + U * t / Fraction(2) ** (8 * k))), places=9)
                self.assertAlmostEqual(
                    m.zk(x, quantum_leaf=True),
                    ep.log2f(Q * (base + 4 * U * t / Fraction(2) ** (4 * k))), places=9)
            f = ep.figures(m)
            self.assertTrue(f["zk"]["designed"])
            self.assertTrue(f["zk_quantum_leaf"]["designed"])
            # With the leaf term in the queries, the proof salt's term 4 t / 2^(4k) binds:
            # lambda = 4k - 2 - log2 Q. The quantum-query placeholder's leaf term binds
            # instead, U times larger.
            self.assertAlmostEqual(f["zk"]["lambda"], 4 * k - 2 - 20, places=2)
            self.assertAlmostEqual(f["zk_quantum_leaf"]["lambda"],
                                   4 * k - 2 - 20 - math.log2(U + 1), places=2)
            # The Lean's form at two digests: U (2^(-4k) / 2 + 2^21 / 2^(8k)) binds.
            two = ep.figures(ep.Model(-100.0, 1, U, k))
            self.assertAlmostEqual(two["zk"]["lambda"], 4 * k + 1 - 20 - math.log2(U), places=2)

    def test_hash_setting_by_profile(self):
        h = {"digest_bytes": 32, "proof_salt_bytes": 32, "leaf_salt_bytes": 32}
        self.assertEqual(ep.check_hash("x", h, "v2"), h)
        self.assertEqual(ep.check_hash("x", dict(h, leaf_salt_bytes=64), "v2")["leaf_salt_bytes"],
                         64)
        for profile in (None, "narrow", "narrow-fp128"):
            with self.assertRaises(SystemExit):
                ep.check_hash("x", h, profile)
        with self.assertRaises(SystemExit):
            ep.check_hash("x", dict(h, leaf_salt_bytes=48), "v2")
        h48 = {"digest_bytes": 48, "proof_salt_bytes": 48, "leaf_salt_bytes": 48}
        self.assertEqual(ep.check_hash("x", h48, "v2q"), h48)
        with self.assertRaises(SystemExit):
            ep.check_hash("x", h48, "wide")


class V2FrontEnd(unittest.TestCase):
    """The rounds of the V2 parameters' front end (plan_rounds.gkr_errors_single, batch_error's
    linear terminal, frobenius_error) by hand."""

    def test_profiles(self):
        self.assertEqual(pr.front_end("mdoc-v2"), (True, True))
        self.assertEqual(pr.front_end("mldsa-emulated-v2q"), (True, True))
        self.assertEqual(pr.front_end("mdoc-narrow"), (False, False))
        self.assertEqual(pr.front_end("mldsa-emulated-wide"), (False, False))
        self.assertEqual(pr.front_end(None), (False, False))

    def test_single_hand_by_hand(self):
        # 17 layers, 152399 wires, 90444 inputs over GF(2^128): w = 18, at most 306 rounds.
        F = 2 ** 128
        g = pr.gkr_errors_single(F, 17, 152399, 90444)
        self.assertEqual((g["w"], g["layers"], g["rounds"]), (18, 17, 306))
        self.assertEqual(g["weights"], Fraction(2, F))
        self.assertEqual(g["sumcheck"], Fraction(2, F))
        self.assertEqual(g["terminal"], Fraction(2, F - 1))
        self.assertEqual(g["input"], Fraction(1, F))
        self.assertEqual(g["round_max"], Fraction(2, F - 1))
        # 2 L + 2 L w over |K|, and 2 L over |K| - 1.
        self.assertEqual(g["sum"], Fraction(34 + 612, F) + Fraction(34, F - 1))
        # No round is above the compiler's charge 3/|K|, and none depends on m_0.
        self.assertLess(g["round_max"], Fraction(3, F))
        self.assertLess(g["round_max"], pr.gkr_errors(F, 17, 152399, 90444)["round_max"])
        with self.assertRaises(ValueError):
            pr.gkr_errors_single(F, 2, 2 ** 40 + 1, 1)

    def test_linear_terminal_and_frobenius(self):
        F = 2 ** 128
        b = dict(name="b", rounds=4, width=16, degree=2, merged=False, bit_phase=4)
        self.assertEqual(pr.batch_error(F, b, True) - pr.batch_error(F, b), Fraction(2, F - 1))
        # A batch of another degree keeps its terminal.
        c = dict(b, degree=3)
        self.assertEqual(pr.batch_error(F, c, True), pr.batch_error(F, c))
        self.assertEqual(pr.frobenius_error(F), Fraction(1, F))

    def record(self):
        """A V2 domain's PQ_PARAMS record by hand: GF(2^128), three layers of 11 rounds in
        all, one batch of degree 2 (4 rounds at width 16: 4 + 30 + 12 + 1 = 47, with a bit
        phase of 4 rounds 55), two packing edges, the Frobenius response, and a MAC key over 6
        chunks in phase 1."""
        rounds = [("batches", 1, 55, 2), ("gkr.weights", 1, 1, 0), ("gkr.point", 2, 2, 0),
                  ("gkr.round", 11, 2, 0), ("gkr.terminal", 3, 0, 2), ("gkr.alpha", 1, 1, 0),
                  ("combinations", 1, 2, 0), ("frobenius", 1, 1, 0), ("phase1", 1, 6, 0)]
        return {"profile": "v2", "half": "H", "half_params": {
            "field": {"characteristic": 2, "degree": 128, "bytes": 16},
            "ligero": {"batching_bits": 114.25, "constraint_bits": 128.0, "column_bits": 113.75},
            "circuit": {"layers": 3, "wires": 2000},
            "front_end": {"single_hand": True, "product_free": True, "frobenius": True,
                          "own_rounds": [dict(name=n, count=c, num=a, nonzero=z)
                                         for n, c, a, z in rounds]}}}

    def test_v2_rounds(self):
        F = 2 ** 128
        v = pr.v2_rounds(self.record())
        self.assertEqual(v["F"], F)
        r = v["rounds"]
        self.assertEqual(r["batches"], dict(count=1, error=Fraction(55, F) + Fraction(2, F - 1)))
        self.assertEqual(r["gkr.round"], dict(count=11, error=Fraction(2, F)))
        self.assertEqual(r["gkr.terminal"], dict(count=3, error=Fraction(2, F - 1)))
        self.assertEqual(r["frobenius"]["error"], pr.frobenius_error(F))
        self.assertEqual(r["phase1"]["error"], Fraction(6, F))
        self.assertEqual(v["round_max"], Fraction(55, F) + Fraction(2, F - 1))
        # 55 + 1 + 2 * 2 + 11 * 2 + 1 + 2 + 1 + 6 = 92 over |K|, and 2 + 3 * 2 = 8 over |K| - 1.
        self.assertEqual(v["sum"], Fraction(92, F) + Fraction(8, F - 1))
        self.assertEqual(v["opening"], {"batching": 114.25, "constraint": 128.0, "column": 113.75})
        # The single-hand kinds are gkr_errors_single's.
        g = pr.gkr_errors_single(F, 3, 2000, 100)
        self.assertEqual(r["gkr.round"]["error"], g["sumcheck"])
        self.assertEqual(r["gkr.terminal"]["error"], g["terminal"])
        self.assertEqual(r["gkr.point"]["error"], g["weights"])
        self.assertEqual(r["gkr.alpha"]["error"], g["input"])
        gkr = sum(r[k]["count"] * r[k]["error"] for k in r if k.startswith("gkr."))
        self.assertLessEqual(gkr, g["sum"])

    def test_v2_rounds_unnamed_field(self):
        """A field without a protocol field id (P-256): |K| is taken as 2^(8 bytes - 1)."""
        e = self.record()
        e["half_params"]["field"] = {"characteristic": None, "degree": None, "bytes": 32}
        v = pr.v2_rounds(e)
        self.assertEqual(v["F"], 2 ** 255)
        self.assertEqual(v["rounds"]["gkr.terminal"]["error"], Fraction(2, 2 ** 255 - 1))

    def test_v2_rounds_rejects(self):
        e = self.record()
        del e["half_params"]["front_end"]
        with self.assertRaises(ValueError):
            pr.v2_rounds(e)
        # A terminal missing for a layer, a Frobenius round the record does not run.
        e = self.record()
        e["half_params"]["front_end"]["own_rounds"][4]["count"] = 2
        with self.assertRaises(ValueError):
            pr.v2_rounds(e)
        e = self.record()
        e["half_params"]["front_end"]["frobenius"] = False
        with self.assertRaises(ValueError):
            pr.v2_rounds(e)
        e = self.record()
        e["half_params"]["front_end"]["own_rounds"].append(
            dict(name="phase1", count=1, num=1, nonzero=0))
        with self.assertRaises(ValueError):
            pr.v2_rounds(e)

    def target_record(self):
        """A V2 domain's record by hand with the round target's objects: GF(2^128) at the target
        3/|K|; a bit-sliced batch of degree 2 narrowed to width 2 with 7 zerocheck variables
        drawn by coordinates and a bit phase of 4 rounds, and a batch at width
        2 with 2 variables drawn in one message; a multiset challenge of numerator 25, a LogUp
        challenge of numerator 15 outside a table of 645 in the same phase, and a MAC key of
        independent chunks (numerator 1): the phase's 25 + 16 + 1 = 42 over |K|, ground by 4
        bits (42 <= 3 2^4)."""
        rounds = [("batch.point", 1, 2, 0), ("batch.coordinate", 7, 1, 0),
                  ("batch.skip", 2, 2, 0), ("batch.round", 9, 3, 0),
                  ("batch.terminal", 2, 0, 2), ("batch.opening", 2, 1, 0),
                  ("batch.bit", 4, 2, 0), ("gkr.weights", 1, 1, 0), ("gkr.point", 2, 2, 0),
                  ("gkr.round", 11, 2, 0), ("gkr.terminal", 3, 0, 2), ("gkr.alpha", 1, 1, 0),
                  ("combinations", 1, 2, 0), ("frobenius", 1, 1, 0), ("phase1", 1, 42, 0)]
        batches = [dict(name="a", degree=2, width=2, rounds=7, parts=1, bit_phase=4,
                        linear_terminal=True, coordinate_points=True),
                   dict(name="b", degree=2, width=2, rounds=2, parts=1, bit_phase=0,
                        linear_terminal=True, coordinate_points=False)]
        challenges = [dict(label="m.delta", phase=1, num=25, excluded=0),
                      dict(label="alpha:H", phase=1, num=15, excluded=645),
                      dict(label="mac.beta", phase=1, num=1, excluded=0)]
        return {"profile": "v2", "half": "H", "half_params": {
            "field": {"characteristic": 2, "degree": 128, "bytes": 16},
            "ligero": {"batching_bits": 127.0, "constraint_bits": 127.0, "column_bits": 126.1},
            "circuit": {"layers": 3, "wires": 2000},
            "front_end": {"single_hand": True, "product_free": True, "frobenius": True,
                          "own_rounds": [dict(name=n, count=c, num=a, nonzero=z,
                                              grind=4 if n == "phase1" else 0)
                                         for n, c, a, z in rounds],
                          "round_target_num": 3, "challenges": challenges,
                          "macs": [dict(name="mac", nch=6, independent_keys=True)],
                          "batches": batches}}}

    def test_v2_recompute(self):
        F = 2 ** 128
        e = self.target_record()
        rc = pr.v2_recompute(e)
        self.assertEqual(rc["batches"][("batch.coordinate", 1, 0)], 7)
        self.assertEqual(rc["batches"][("batch.point", 2, 0)], 1)
        self.assertEqual(rc["batches"][("batch.skip", 2, 0)], 2)
        self.assertEqual(rc["batches"][("batch.round", 3, 0)], 9)
        self.assertEqual(rc["batches"][("batch.terminal", 0, 2)], 2)
        self.assertEqual(rc["batches"][("batch.bit", 2, 0)], 4)
        self.assertNotIn(("batch.gamma", 0, 0), rc["batches"])
        ph = rc["phases"][1]
        self.assertEqual(ph["plain"], 42)
        # The phase, exactly, before its grind: the key's 1/|K| and the two challenges', below
        # the listed 42/|K|; ground by 4 bits, within the target 3/|K|.
        exact = Fraction(1, F) + Fraction(25, F) + Fraction(15, F - 645)
        self.assertEqual(ph["exact"], exact)
        self.assertLess(exact, Fraction(42, F))
        self.assertLessEqual(Fraction(42, F) / 16, Fraction(3, F))
        # The compiler's list agrees, and its largest numerator bound is the floor 3: a
        # multilinear round's 3/|K| and a terminal's 2/(|K| - 1) <= 3/|K|.
        self.assertEqual(pr.check_v2_recompute(e), 3)
        self.assertLess(Fraction(2, F - 1), Fraction(3, F))
        self.assertGreater(Fraction(2, F - 1), Fraction(2, F))
        # The listed rounds (v2_rounds) hold the batch kinds, a repeated kind under a key of
        # its own.
        v = pr.v2_rounds(e)
        self.assertEqual(v["rounds"]["batch.round"], dict(count=9, error=Fraction(3, F)))
        self.assertEqual(v["round_max"], Fraction(3, F))

    def eval_record(self, k=315, t=31):
        """target_record with the evaluation test on the tableau (N, k, t, s) = (4414, k, t,
        14): a cube of k - t positions."""
        e = self.target_record()
        v = pr.v2_opening_recompute({"half_params": {"ligero": dict(
            evaluation_test=True, k=k, t=t, s=14, N=4414, A=k + 29)}})
        e["half_params"]["ligero"].update(
            evaluation_test=True, k=k, t=t, s=14, N=4414, A=k + 29, eval_rounds=v["rounds"],
            eval_cube=v["cube"], eval_first_restricted=v["restricted"])
        e["half_params"]["front_end"]["opening_rounds"] = [
            dict(name=n, count=c, num=a, nonzero=z) for n, c, a, z in v["list"]]
        return e

    def test_v2_opening_recompute(self):
        # The mDL's hash domain: 284 positions, 9 rounds, the first challenge from K without 1.
        e = self.eval_record()
        v = pr.v2_opening_recompute(e)
        self.assertEqual((v["cube"], v["rounds"], v["restricted"]), (284, 9, True))
        self.assertEqual(v["list"], [("ligero.eval.beta", 1, 2, 0), ("ligero.eval.rho", 1, 1, 0),
                                     ("ligero.eval.round1", 1, 0, 2),
                                     ("ligero.eval.round", 8, 2, 0)])
        # At the floor target 3/|K| every one of them is within the target: the largest is
        # the restricted round's 2/(|K| - 1) <= 3/|K|.
        self.assertEqual(pr.check_v2_recompute(e), 3)
        # A cube that is a power of two: no restricted round, 2/|K|.
        p = self.eval_record(k=287, t=31)
        v = pr.v2_opening_recompute(p)
        self.assertEqual((v["cube"], v["rounds"], v["restricted"]), (256, 8, False))
        self.assertEqual(v["list"][2], ("ligero.eval.round1", 1, 2, 0))
        self.assertEqual(pr.check_v2_recompute(p), 3)
        # A record without the evaluation test has no such rounds.
        self.assertIsNone(pr.v2_opening_recompute(self.target_record()))
        # A cube of 2^j + 1 positions is refused; so is a cutoff that is not k + 2s + 1.
        with self.assertRaises(ValueError):
            self.eval_record(k=288, t=31)
        e = self.eval_record()
        e["half_params"]["ligero"]["A"] += 1
        with self.assertRaises(ValueError):
            pr.check_v2_recompute(e)
        # The list against the tableau: a round listed over |K| in place of |K| - 1, a missing
        # round, a wrong count of rounds in the record, rounds listed without the test.
        e = self.eval_record()
        e["half_params"]["front_end"]["opening_rounds"][2].update(num=2, nonzero=0)
        with self.assertRaises(ValueError):
            pr.check_v2_recompute(e)
        e = self.eval_record()
        del e["half_params"]["front_end"]["opening_rounds"][1]
        with self.assertRaises(ValueError):
            pr.check_v2_recompute(e)
        e = self.eval_record()
        e["half_params"]["ligero"]["eval_rounds"] = 8
        with self.assertRaises(ValueError):
            pr.check_v2_recompute(e)
        e = self.eval_record()
        e["half_params"]["ligero"]["evaluation_test"] = False
        with self.assertRaises(ValueError):
            pr.check_v2_recompute(e)
        # A target below the restricted round: the numerator 3 against B = 2.
        e = self.eval_record()
        e["half_params"]["front_end"]["own_rounds"] = []
        e["half_params"]["front_end"]["batches"] = []
        e["half_params"]["front_end"]["challenges"] = []
        e["half_params"]["front_end"]["round_target_num"] = 2
        with self.assertRaises(ValueError):
            pr.check_v2_recompute(e)
        e["half_params"]["front_end"]["round_target_num"] = 3
        self.assertEqual(pr.check_v2_recompute(e), 3)

    def exact_record(self, goal):
        """target_record at the top of the ladder: selector-free batches (a multilinear round of
        2), the combinations one round each, the phase ground by 5 bits (42 <= 2 2^5), and the
        exact target GOAL."""
        e = self.target_record()
        fe = e["half_params"]["front_end"]
        for b in fe["batches"]:
            b["selector_free"] = True
        for r in fe["own_rounds"]:
            if r["name"] == "batch.round":
                r["num"] = 2
            if r["name"] == "phase1":
                r["grind"] = 5
            if r["name"] == "combinations":
                r["count"], r["num"] = 2, 1
        fe["round_target_num"] = goal["over_field"]
        fe["round_target"] = goal
        return e

    def test_v2_recompute_exact_target(self):
        F = 2 ** 128
        last = dict(half_bits=253, num=2, den=str(F - 1), over_field=2, over_nonzero=2)
        e = self.exact_record(last)
        # Every round is at most 2 over its challenge set: the terminals' 2/(|K| - 1) meet
        # 2/(M - 1) with equality.
        self.assertEqual(pr.check_v2_recompute(e), 3)
        self.assertTrue(pr.meets_round_target(Fraction(2, F - 1), last))
        self.assertFalse(pr.meets_round_target(Fraction(3, F), last))
        # The half-bit rung 2^-126.5 holds them too; 2^-127 holds 2/|K| and not 2/(|K| - 1).
        h253 = dict(half_bits=253, num=0, den="", over_field=2, over_nonzero=2)
        self.assertEqual(pr.check_v2_recompute(self.exact_record(h253)), 3)
        h254 = dict(half_bits=254, num=0, den="", over_field=2, over_nonzero=1)
        self.assertTrue(pr.meets_round_target(Fraction(2, F), h254))
        self.assertFalse(pr.meets_round_target(Fraction(2, F - 1), h254))
        with self.assertRaises(ValueError):
            pr.check_v2_recompute(self.exact_record(h254))
        # One rung above the last: 1 over the challenge set.
        with self.assertRaises(ValueError):
            pr.check_v2_recompute(self.exact_record(
                dict(half_bits=255, num=1, den=str(F - 1), over_field=1, over_nonzero=1)))
        # A prefixed round (3/|K|) is above the last rung; a numerator that is not the largest
        # within the target is a mismatch.
        e = self.exact_record(last)
        for b in e["half_params"]["front_end"]["batches"]:
            b["selector_free"] = False
        for r in e["half_params"]["front_end"]["own_rounds"]:
            if r["name"] == "batch.round":
                r["num"] = 3
        with self.assertRaises(ValueError):
            pr.check_v2_recompute(e)
        with self.assertRaises(ValueError):
            pr.check_v2_recompute(self.exact_record(dict(last, over_nonzero=1)))
        # A larger field under the same rung (a system whose smallest field is M): its
        # numerators are the floor of 2 |K| / (M - 1).
        M = (2 ** 64 - 2 ** 32 + 1) ** 2
        big = dict(half_bits=253, num=2, den=str(M - 1), over_field=2 * F // (M - 1),
                   over_nonzero=2 * (F - 1) // (M - 1))
        self.assertEqual(big["over_field"], 2)
        self.assertEqual(pr.check_v2_recompute(self.exact_record(big)), 3)

    def test_v2_recompute_rejects(self):
        # A skip left wide, a phase listed below its challenges' sum, a phase ground too little,
        # a round above the target: each is a mismatch.
        e = self.target_record()
        e["half_params"]["front_end"]["batches"][0]["width"] = 16
        with self.assertRaises(ValueError):
            pr.check_v2_recompute(e)
        e = self.target_record()
        e["half_params"]["front_end"]["own_rounds"][-1]["num"] = 1
        with self.assertRaises(ValueError):
            pr.check_v2_recompute(e)
        e = self.target_record()
        e["half_params"]["front_end"]["own_rounds"][-1]["grind"] = 3
        with self.assertRaises(ValueError):
            pr.check_v2_recompute(e)
        e = self.target_record()
        e["half_params"]["front_end"]["round_target_num"] = 3
        e["half_params"]["front_end"]["batches"][1]["coordinate_points"] = True
        with self.assertRaises(ValueError):
            pr.check_v2_recompute(e)
        e = self.target_record()
        e["half_params"]["front_end"]["round_target_num"] = 2
        with self.assertRaises(ValueError):
            pr.check_v2_recompute(e)
        # A record of a run before the round target's objects.
        e = self.record()
        with self.assertRaises(ValueError):
            pr.v2_recompute(e)

    def test_report_rounds(self):
        report = ("domain H\n  own rounds -log2: batches 122.2 gkr 127.0 combinations 127.0\n"
                  "  own rounds list: batches x1 55+2nz gkr.weights x1 1+0nz gkr.terminal x3 0+2nz"
                  " phase1 x1 6+0nz\n  constraints: circuit=1\ndomain A\n"
                  "  own rounds list: combinations x1 1+0nz\n")
        self.assertEqual(pr.report_rounds(report), [
            [dict(name="batches", count=1, num=55, nonzero=2),
             dict(name="gkr.weights", count=1, num=1, nonzero=0),
             dict(name="gkr.terminal", count=3, num=0, nonzero=2),
             dict(name="phase1", count=1, num=6, nonzero=0)],
            [dict(name="combinations", count=1, num=1, nonzero=0)]])


class Designed(unittest.TestCase):
    """The designed classical bounds (typed, seal): the formulas by hand, the sum S, and the
    ROM run's rows."""

    @classmethod
    def setUpClass(cls):
        cls.out = json.loads(json.dumps(ep.evaluate(RUN, fork_join=True)))

    def test_formulas_by_hand(self):
        # Exact rationals against the log-domain evaluation, at the ECDSA mDL's scale.
        kappa = Fraction(3, 2 ** 115)
        S = kappa * Fraction(5, 2)
        kq, U, k, D = 6695, 12000, 32, 2
        lk, lS = ep.log2f(kappa), ep.log2f(S)
        for coeff in (ep.COLLISION, ep.COLLISION + 7):
            m = ep.Model(lk, kq, U, k, coeff)
            for x in (0, 1, 7, 20, 40, 64, 100, 113, 120, 127):
                t = Fraction(2) ** x
                typed = t * kappa + S + kappa + coeff * (t + kq) ** 2 / Fraction(2) ** (8 * k)
                seal = (t * (kappa + coeff * t / Fraction(2) ** (8 * k))
                        + Fraction(kq + D + 1, 2 ** (8 * k)))
                today = (t + kq) * (kappa + coeff * (t + kq) / Fraction(2) ** (8 * k))
                self.assertAlmostEqual(m.rom_typed(x, lS), ep.log2f(typed), places=9)
                self.assertAlmostEqual(m.rom_sealed(x, D), ep.log2f(seal), places=9)
                self.assertAlmostEqual(m.rom(x), ep.log2f(today), places=9)
                # seal <= typed <= today here (S + kappa <= kq kappa).
                self.assertLessEqual(seal, typed)
                self.assertLessEqual(typed, today)

    def test_figures_by_hand(self):
        # At t = 1 the typed error is (2 + S/kappa) kappa and the seal's is kappa, up to terms
        # below 2^-200; the minimum over t is there or, for the seal, on the plateau t kappa.
        lk, kq, k, D = -113.9777, 6695, 32, 2
        S = Fraction(20014, 10000) * Fraction(2.0 ** lk)
        d = ep.designed(lk, kq, 12000, k, S, D, True, cP=3)
        self.assertAlmostEqual(d["typed_rom"]["lambda"], 113.9777 - math.log2(4.0014), places=3)
        self.assertEqual(d["typed_rom"]["log2_t"], 0.0)
        self.assertAlmostEqual(d["sealed_rom"]["lambda"], 113.9777, delta=1e-3)
        self.assertAlmostEqual(d["S_over_kappa"], 2.0014, places=4)
        self.assertAlmostEqual(d["seal_term_log2"], math.log2(6698) - 256, places=3)
        self.assertEqual(d["domains"], 2)
        self.assertIn("no Lean theorem", d["status"])
        # The fork-join coefficient moves neither at these sizes.
        self.assertAlmostEqual(d["fork_join"]["typed_rom"]["lambda"], d["typed_rom"]["lambda"],
                               places=3)
        self.assertAlmostEqual(d["fork_join"]["sealed_rom"]["lambda"],
                               d["sealed_rom"]["lambda"], places=3)
        # Without a seal: no seal figure.
        d = ep.designed(lk, kq, 12000, k, S, D, False)
        self.assertIsNone(d["sealed_rom"])
        self.assertIsNone(d["seal_term_log2"])
        self.assertNotIn("fork_join", d)
        # SHA-384: the seal's additive term is over 2^384. At a kappa of 2^-236.5 the
        # collision term c' t^2 / 2^384 binds first: the error reaches 1 at t = 2^184, where
        # log2 t = (384 - 16)/2.
        d = ep.designed(-236.5, 9000, 20000, 48, Fraction(2.0 ** -236.5) * 3, 2, True)
        self.assertAlmostEqual(d["seal_term_log2"], math.log2(9003) - 384, places=3)
        self.assertAlmostEqual(d["sealed_rom"]["lambda"], 184.0, delta=1e-3)
        self.assertAlmostEqual(d["typed_rom"]["lambda"], 184.0, delta=1e-3)
        # At a kappa the collision term does not reach, the seal's figure is kappa's bits.
        d = ep.designed(-150.25, 9000, 20000, 48, Fraction(2.0 ** -150.25) * 3, 2, True)
        self.assertAlmostEqual(d["sealed_rom"]["lambda"], 150.25, delta=1e-3)
        self.assertAlmostEqual(d["typed_rom"]["lambda"], 150.25 - math.log2(5), delta=1e-3)

    def test_verifier_round_sum(self):
        f = Fraction
        errs = {"domains": {"H": {"ip": {"batches": f(1, 8), "combinations": f(1, 16)}},
                            "A": {"ip": {"gkr": f(1, 32)}}},
                "phases": {1: f(1, 64), 2: f(1, 128)}}
        ligero = {"H": {"commit": f(1, 256), "test": f(1, 512), "column": f(1, 1024),
                        "subfield": f(1, 2048), "F": 7},
                  "A": {"commit": f(1, 4096), "test": 0, "column": 0, "subfield": 0, "F": 7}}
        self.assertEqual(ep.verifier_round_sum(errs, ligero),
                         f(1, 8) + f(1, 16) + f(1, 32) + f(1, 64) + f(1, 128) + f(1, 256)
                         + f(1, 512) + f(1, 1024) + f(1, 2048) + f(1, 4096))

    def test_rom_run(self):
        # Every system of the ROM run: no seal figure; the typed figure is above the proved
        # one and at most kappa's bits; S is at least the largest round and at most n rounds
        # at the largest.
        self.assertGreater(len(self.out["cases"]), 0)
        for r in self.out["cases"]:
            d = r["designed"]
            self.assertFalse(d["seal"], r["case"])
            self.assertIsNone(d["sealed_rom"], r["case"])
            kappa = r["kappa"]["lean"]["bits"]
            self.assertGreater(d["typed_rom"]["lambda"], r["rom"]["lambda"], r["case"])
            self.assertLess(d["typed_rom"]["lambda"], kappa, r["case"])
            self.assertGreaterEqual(d["S_over_kappa"], 1.0, r["case"])
            self.assertLessEqual(d["S_over_kappa"], r["n"], r["case"])
            self.assertEqual(d["domains"], len(r["domains"]), r["case"])
            self.assertAlmostEqual(
                d["typed_rom"]["lambda"],
                kappa - math.log2(2 + d["S_over_kappa"]), delta=0.01, msg=r["case"])

    def test_markdown(self):
        md = ep.markdown(self.out)
        first, sep, second = md.partition("## Designed classical bounds (not proved in Lean)")
        self.assertTrue(sep)
        # The first table is the published one: no designed figure in it.
        self.assertNotIn("typed", first)
        self.assertIn("| System | completeness | kappa (Lean) |", first)
        self.assertIn("| System | S | S / kappa | D | lambda ROM typed | lambda ROM seal |",
                      second)
        self.assertIn("no seal", second)
        rows = [l for l in second.splitlines() if l.startswith("| gh-")]
        self.assertEqual(len(rows), sum(1 for r in self.out["cases"]
                                        if r["case"].startswith("gh-")))


if __name__ == "__main__":
    unittest.main()
