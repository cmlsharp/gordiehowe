#!/usr/bin/env python3
# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

"""Regression checks for runtime-smoke manifest enforcement and case bounds; no Lean build."""

import hashlib
import importlib.util
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile
import unittest

SCRIPT = Path(__file__).resolve().parents[1] / "test_runtime_smoke.py"
SPEC = importlib.util.spec_from_file_location("runtime_smoke", SCRIPT)
SMOKE = importlib.util.module_from_spec(SPEC)
sys.modules[SPEC.name] = SMOKE
SPEC.loader.exec_module(SMOKE)


class ManifestTests(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.formal = self.root / "formal"
        self.formal.mkdir()
        self.source = self.formal / "Example.lean"
        self.source.write_text("def example := 42\n")
        self.manifest = self.root / "manifest.json"
        self.files = {"formal/Example.lean": SMOKE.digest(self.source)}

    def write_manifest(self, files):
        self.manifest.write_text(json.dumps({"base": "review", "files": files}))

    def validate(self):
        return SMOKE.validate_source_manifest(self.manifest, self.formal)

    def test_matching_sources_and_count(self):
        second = self.formal / "Second.lean"
        second.write_text("def second := true\n")
        self.files["formal/Second.lean"] = SMOKE.digest(second)
        self.write_manifest(self.files)
        digest, count = self.validate()
        self.assertEqual(count, 2)
        self.assertEqual(digest, hashlib.sha256(self.manifest.read_bytes()).hexdigest())

    def test_modified_and_missing_sources(self):
        self.write_manifest(self.files)
        self.source.write_text("def example := 43\n")
        with self.assertRaisesRegex(ValueError, "SHA256 mismatch"):
            self.validate()
        self.source.unlink()
        with self.assertRaisesRegex(ValueError, "missing file"):
            self.validate()

    def test_invalid_schema(self):
        for value in (None, [], {}, {"files": []}, {"files": {}},
                      {"files": {"formal/Example.lean": "wrong"}},
                      {"files": {"formal/Example.lean": 42}}):
            with self.subTest(value=value):
                self.manifest.write_text(json.dumps(value))
                with self.assertRaises(ValueError):
                    self.validate()
        self.manifest.write_text("{broken json")
        with self.assertRaises(ValueError):
            self.validate()

    def test_paths_cannot_escape_or_use_another_root(self):
        for name in ("Example.lean", "/formal/Example.lean", "formal/../Example.lean",
                     "formal/./Example.lean", "formal//Example.lean", "formal\\Example.lean"):
            with self.subTest(name=name):
                self.write_manifest({name: "0" * 64})
                with self.assertRaisesRegex(ValueError, "invalid manifest source path"):
                    self.validate()
        outside = self.root / "Outside.lean"
        outside.write_text("def outside := 0\n")
        (self.formal / "Link.lean").symlink_to(outside)
        self.write_manifest({"formal/Link.lean": SMOKE.digest(outside)})
        with self.assertRaisesRegex(ValueError, "escapes formal tree"):
            self.validate()

    def test_duplicate_keys_rejected(self):
        self.manifest.write_text('{"files":{"formal/X.lean":"a","formal/X.lean":"b"}}')
        with self.assertRaisesRegex(ValueError, "duplicate manifest key"):
            self.validate()

    def test_cli_rejects_before_emitting_or_running(self):
        self.write_manifest(self.files)
        self.source.write_text("def example := 0\n")
        output = self.root / "output"
        result = subprocess.run(
            [sys.executable, str(SCRIPT), "--formal", str(self.formal),
             "--source-manifest", str(self.manifest), "--output", str(output), "--emit-only"],
            capture_output=True, text=True, timeout=10, check=False,
        )
        self.assertNotEqual(result.returncode, 0)
        self.assertIn("SHA256 mismatch", result.stderr)
        self.assertFalse(output.exists())


class CaseBoundTests(unittest.TestCase):
    """run_case: the bound that stopped a case, and its CPU time and peak RSS."""

    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name)
        self.log = self.root / "case.log"

    def run_case(self, code, memory="1G", **bounds):
        return SMOKE.run_case([sys.executable, "-c", code], self.root, self.log, memory, **bounds)

    def test_completed_case_reports_usage(self):
        row = self.run_case("b = bytearray(64 * 2**20); print(len(b))")
        self.assertEqual((row["exit_code"], row["limit"]), (0, None))
        self.assertGreaterEqual(row["peak_rss_kib"], 64 * 1024)
        self.assertIn(str(64 * 2**20), self.log.read_text())

    def test_spinning_case_stops_at_cpu_bound(self):
        row = self.run_case("while True: pass", cpu_seconds=1, wall_seconds=60)
        self.assertNotEqual(row["exit_code"], 0)
        self.assertEqual(row["limit"], "cpu")
        self.assertGreaterEqual(row["cpu_seconds"], 1)
        self.assertLess(row["seconds"], 30)

    def test_waiting_case_stops_at_wall_bound(self):
        row = self.run_case("import time; time.sleep(60)", cpu_seconds=10, wall_seconds=1)
        self.assertEqual((row["exit_code"], row["limit"]), (124, "wall"))
        self.assertLess(row["seconds"], 30)

    def test_memory_bound(self):
        row = self.run_case("import time; b = bytearray(b'x' * (400 * 2**20)); time.sleep(10)",
                            memory="100M")
        self.assertEqual((row["exit_code"], row["limit"]), (137, "memory"))

    def test_outside_kill_is_named(self):
        row = self.run_case("import os, signal; os.kill(os.getpid(), signal.SIGKILL)")
        self.assertEqual(row["limit"], "signal 9")

    def test_memory_bound_defaults(self):
        saved = os.environ.pop("PQ_MEM_MAX", None)
        self.addCleanup(lambda: saved is None or os.environ.__setitem__("PQ_MEM_MAX", saved))
        self.assertEqual(SMOKE.case_memory(), SMOKE.CASE_MEMORY)
        os.environ["PQ_MEM_MAX"] = "300G"
        self.assertEqual(SMOKE.case_memory(), SMOKE.CASE_MEMORY)
        os.environ["PQ_MEM_MAX"] = "1G"
        self.assertEqual(SMOKE.case_memory(), "1G")
        os.environ["PQ_MEM_MAX"] = "lots"
        with self.assertRaises(ValueError):
            SMOKE.case_memory()
        os.environ.pop("PQ_MEM_MAX")

    def test_cli_runs_without_pq_environment(self):
        formal = self.root / "formal"
        certified = formal / "GordieHoweCerts/Generated/SHA256/Batched64B/ROMParams/Certified.lean"
        certified.parent.mkdir(parents=True)
        certified.write_text("")
        bindir = self.root / "bin"
        bindir.mkdir()
        (bindir / "lake").write_text("#!/bin/sh\necho fake lake\nexit 1\n")
        (bindir / "lake").chmod(0o755)
        env = {k: v for k, v in os.environ.items() if k not in ("PQ_MEM_MAX", "PQ_LAKE_JOBS")}
        env["PATH"] = f"{bindir}:{env['PATH']}"
        output = self.root / "output"
        result = subprocess.run(
            [sys.executable, str(SCRIPT), "--formal", str(formal), "--output", str(output),
             "--case", "sha256.source_width"],
            capture_output=True, text=True, timeout=60, check=False, env=env,
        )
        self.assertEqual(result.returncode, 1, result.stderr)
        self.assertIn(f"{SMOKE.CASE_CPU_SECONDS} CPU seconds, {SMOKE.CASE_MEMORY}", result.stdout)
        row = json.loads((output / "results.json").read_text())["cases"][0]
        self.assertEqual((row["status"], row["exit_code"], row["limit"]), ("failed", 1, None))
        self.assertIn("fake lake", (output / "sha256.source_width.log").read_text())


if __name__ == "__main__":
    unittest.main()
