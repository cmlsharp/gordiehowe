# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

from pathlib import Path
import subprocess
import tempfile
import unittest

import export_application as ea

GOOD = "- C++ commit: `c`\n- bench run: `r`\n"


class CheckRootTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.base = self.root / "GordieHoweCerts" / "Generated" / "P" / "V2Params"
        self.base.mkdir(parents=True)

    def write(self, name, text):
        (self.base / name).write_text(text)

    def problems(self):
        return ea.check_root(self.root, "c", "r")

    def test_good_root_passes(self):
        self.write("Program.lean", "import X\n\ngh_format 4\n\n" + GOOD)
        self.write("Params.lean", "import Y\n\ngh_format 4\n\n" + GOOD)
        self.write("Data.lean", GOOD)
        self.assertEqual(self.problems(), [])

    def test_program_without_data_needs_no_parameters(self):
        self.write("Program.lean", "gh_format 4\n" + GOOD)
        self.assertEqual(self.problems(), [])

    def test_problems_are_named(self):
        self.write("Program.lean", "gh_format 3\n- C++ commit: `other`\n")
        self.write("Data.lean", "- bench run: `other`\n")
        self.write("Tableau.lean", "")
        found = "\n".join(self.problems())
        for want in ("Program.lean does not state gh_format 4", "data without parameters",
                     "a tableau module", "C++ commit other", "bench run other"):
            self.assertIn(want, found)

    def test_empty_root_fails(self):
        self.base.rmdir()
        self.assertEqual(len(self.problems()), 1)

    def test_every_v2_profile_has_a_step(self):
        self.assertEqual(len(ea.V2_PROFILES), 14)
        for profile, application, executable, pattern in ea.V2_STEPS:
            self.assertTrue(executable.startswith("gordiehowe/") and pattern)


class SourceCommitTests(unittest.TestCase):
    def test_reads_the_build_source(self):
        lib = Path(__file__).resolve().parent.parent / "lib"
        head = subprocess.run(["git", "-C", str(lib), "rev-parse", "HEAD"],
                              stdout=subprocess.PIPE, check=True).stdout.decode().strip()
        with tempfile.TemporaryDirectory() as folder:
            build = Path(folder)
            (build / "CMakeCache.txt").write_text(f"CMAKE_HOME_DIRECTORY:INTERNAL={lib}\n")
            self.assertRegex(ea.source_commit(build), rf"^{head}(-dirty)?$")

    def test_no_checkout_fails(self):
        with tempfile.TemporaryDirectory() as folder:
            build = Path(folder)
            (build / "CMakeCache.txt").write_text(f"CMAKE_HOME_DIRECTORY:INTERNAL={folder}\n")
            with self.assertRaises(RuntimeError):
                ea.source_commit(build)


if __name__ == "__main__":
    unittest.main()
