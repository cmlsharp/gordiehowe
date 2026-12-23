#!/usr/bin/env python3
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

"""Tests of peak_mem.py: the measurement against children of known size, a
compile/prove/verify round trip through files with a tampered proof
rejected, and the timeout.

Usage: python3 benchmarks/peak_mem_test.py
"""
import json
import os
import pathlib
import sys
import tempfile
import textwrap
import unittest

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import peak_mem  # noqa: E402

PY = sys.executable
MIB = 1024

# A child that touches N MiB (every page written), then exits.
ALLOC = "import sys; b = bytearray(b'\\x01') * (int(sys.argv[1]) << 20)"

# A toy proof system with the three stages: compile writes the "circuit"
# (and holds BIG MiB while doing so), prove reads it and writes a proof
# bound to it, verify recomputes it. Each prints its own breakdown line.
TOY = textwrap.dedent("""
    import hashlib, pathlib, sys, time
    stage, art = sys.argv[1], pathlib.Path(sys.argv[2])
    circuit = art / "circuit"
    if stage == "compile":
        big = bytearray(b"\\x01") * (int(sys.argv[3]) << 20)
        circuit.write_bytes(hashlib.sha256(bytes(big[:64])).digest())
        print("TOY stage=compile ok=1")
        sys.exit(0)
    if stage == "inproc":
        big = bytearray(b"\\x01") * (int(sys.argv[4]) << 20)
        stage = "prove"
    if not circuit.exists():
        sys.exit(3)
    c = circuit.read_bytes()
    proof = pathlib.Path(sys.argv[3])
    t0 = time.monotonic()
    if stage == "prove":
        proof.write_bytes(hashlib.sha256(c + b"statement").digest() * 4)
        print(f"TOY stage=prove prove={1000*(time.monotonic()-t0):.3f} ok=1")
        sys.exit(0)
    ok = proof.read_bytes() == hashlib.sha256(c + b"statement").digest() * 4
    print(f"TOY stage=verify ok={int(ok)}")
    sys.exit(0 if ok else 1)
""")


class Measure(unittest.TestCase):
    def peak(self, mib, tmp):
        rec = peak_mem.measure([PY, "-c", ALLOC, str(mib)],
                               peak_mem.clean_env({}), [],
                               pathlib.Path(tmp) / f"a{mib}.log", 120, None)
        self.assertEqual(rec["exit"], 0)
        return rec["maxrss_kb"]

    def test_known_allocation(self):
        with tempfile.TemporaryDirectory() as tmp:
            base = self.peak(0, tmp)
            for mib in (64, 256):
                delta = (self.peak(mib, tmp) - base) / MIB
                # bytearray * n builds the result in place: one copy of
                # MIB MiB; the interpreter's own peak may overlap by a few
                # MiB.
                self.assertGreater(delta, mib - 8, (mib, delta))
                self.assertLess(delta, 1.05 * mib + 8, (mib, delta))

    def test_peak_is_the_childs_own(self):
        # A second, small child after a large one reports its own peak:
        # wait4's rusage is per child, not the parent's running maximum.
        with tempfile.TemporaryDirectory() as tmp:
            self.peak(256, tmp)
            small = self.peak(0, tmp)
            self.assertLess(small / MIB, 64)

    def test_timeout(self):
        with tempfile.TemporaryDirectory() as tmp:
            rec = peak_mem.measure([PY, "-c", "import time; time.sleep(60)"],
                                   peak_mem.clean_env({}), [],
                                   pathlib.Path(tmp) / "t.log", 1, None)
            self.assertTrue(rec["timed_out"])
            self.assertNotEqual(rec["exit"], 0)
            self.assertLess(rec["wall_s"], 30)

    def test_malloc_environment_cleared(self):
        os.environ["GLIBC_TUNABLES"] = "glibc.malloc.arena_max=1"
        os.environ["MALLOC_ARENA_MAX"] = "1"
        try:
            env = peak_mem.clean_env({"X": 1})
        finally:
            del os.environ["GLIBC_TUNABLES"], os.environ["MALLOC_ARENA_MAX"]
        self.assertNotIn("GLIBC_TUNABLES", env)
        self.assertNotIn("MALLOC_ARENA_MAX", env)
        self.assertEqual(env["X"], "1")


class Cgroup(unittest.TestCase):
    # Runs where this process may make leaf cgroups with the memory
    # controller: under systemd-run --user --scope -p Delegate=yes.
    def test_memory_peak(self):
        cg = peak_mem.Cgroups()
        if not peak_mem.delegated() or not cg.setup():
            self.skipTest(f"no delegated cgroup: {cg.reason}")
        with tempfile.TemporaryDirectory() as tmp:
            rec = peak_mem.measure([PY, "-c", ALLOC, "256"],
                                   peak_mem.clean_env({}), [],
                                   pathlib.Path(tmp) / "c.log", 120, cg)
        self.assertEqual(rec["exit"], 0)
        # The cgroup's charge covers the resident set (and page cache).
        self.assertGreaterEqual(rec["cgroup_peak_kb"], 0.95 * rec["maxrss_kb"])
        self.assertGreater(rec["cgroup_peak_kb"] / MIB, 250)


class RoundTrip(unittest.TestCase):
    def test_split_stages(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp = pathlib.Path(tmp)
            toy = tmp / "toy.py"
            toy.write_text(TOY)
            spec = {
                "vars": {"py": PY, "toy": str(toy)},
                "systems": {"toy": {
                    "compile": ["{py}", "{toy}", "compile", "{artifacts}",
                                "{big}"],
                    "prove": ["{py}", "{toy}", "prove", "{artifacts}",
                              "{proof}"],
                    "verify": ["{py}", "{toy}", "verify", "{artifacts}",
                               "{proof}"],
                    "inproc": ["{py}", "{toy}", "inproc", "{artifacts}",
                               "{proof}", "{big}"],
                    "phase_prefix": "TOY",
                }},
                "cases": [{"name": "toy", "system": "toy", "big": "200",
                           "profiles": ["p"], "threads": ["single"]}],
            }
            cases = tmp / "cases.json"
            cases.write_text(json.dumps(spec))
            out = tmp / "out"
            st = peak_mem.main(["run", str(cases), "--out", str(out),
                                "--reps", "2", "--cgroup", "off",
                                "--timeout", "120"])
            self.assertEqual(st, 0)
            recs = [json.loads(l) for l in
                    (out / "raw.jsonl").read_text().splitlines()]
            by = {}
            for r in recs:
                by.setdefault(r["stage"], []).append(r)
            self.assertEqual(len(by["compile"]), 1)
            self.assertEqual(len(by["prove"]), 2)
            self.assertEqual(len(by["verify"]), 2)
            self.assertTrue(all(r["exit"] == 0 for r in by["verify"]))
            self.assertEqual(by["verify"][0]["phases"]["ok"], 1.0)
            self.assertIn("prove", by["prove"][0]["phases"])
            # The tampered proof is rejected.
            self.assertEqual(len(by["tamper"]), 1)
            self.assertEqual(by["tamper"][0]["exit"], 1)
            self.assertTrue(by["tamper"][0]["tamper_rejected"])
            # The separate prover does not carry the compile's 200 MiB;
            # the same-process one does.
            prove = max(r["maxrss_kb"] for r in by["prove"]) / MIB
            inproc = min(r["maxrss_kb"] for r in by["inproc"]) / MIB
            compile_ = by["compile"][0]["maxrss_kb"] / MIB
            self.assertLess(prove, 64)
            self.assertGreater(inproc, 190)
            self.assertGreater(compile_, 190)
            rows = (out / "summary.tsv").read_text().splitlines()
            self.assertEqual(len(rows), 1 + 5)  # compile prove verify inproc tamper
            self.assertTrue((out / "meta.json").exists())

    def test_failed_compile_is_reported(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp = pathlib.Path(tmp)
            spec = {
                "systems": {"bad": {
                    "compile": [PY, "-c", "import os; os.abort()"],
                    "prove": [PY, "-c", "pass"],
                    "verify": [PY, "-c", "pass"],
                }},
                "cases": [{"name": "bad", "system": "bad"}],
            }
            cases = tmp / "cases.json"
            cases.write_text(json.dumps(spec))
            st = peak_mem.main(["run", str(cases), "--out", str(tmp / "o"),
                                "--reps", "1", "--cgroup", "off"])
            self.assertEqual(st, 1)
            rows = (tmp / "o" / "summary.tsv").read_text().splitlines()
            self.assertEqual(len(rows), 2)
            self.assertIn("compile", rows[1].split("\t"))

    def test_prover_without_compile_fails_cleanly(self):
        with tempfile.TemporaryDirectory() as tmp:
            tmp = pathlib.Path(tmp)
            toy = tmp / "toy.py"
            toy.write_text(TOY)
            spec = {
                "vars": {"py": PY, "toy": str(toy)},
                "systems": {"toy": {
                    "prove": ["{py}", "{toy}", "prove", "{artifacts}",
                              "{proof}"],
                    "verify": ["{py}", "{toy}", "verify", "{artifacts}",
                               "{proof}"],
                }},
                "cases": [{"name": "toy", "system": "toy"}],
            }
            cases = tmp / "cases.json"
            cases.write_text(json.dumps(spec))
            st = peak_mem.main(["run", str(cases), "--out", str(tmp / "o"),
                                "--reps", "1", "--cgroup", "off"])
            self.assertEqual(st, 1)


if __name__ == "__main__":
    unittest.main()
