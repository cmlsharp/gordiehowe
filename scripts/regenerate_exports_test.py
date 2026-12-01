# Copyright 2026 Chad Sharp and Paul Grubbs
# SPDX-License-Identifier: Apache-2.0

import contextlib
import io
from pathlib import Path
import tempfile
import unittest

import regenerate_exports as re_exports

PROGRAMS = frozenset({"P/ROMParams"})
GOOD = "- C++ commit: `EXPORTER_COMMIT`\n- bench run: `exports`\n"
FAKE = """#!/bin/sh
# The fake exporter: writes its files below the directory after --dir.
while [ $# -gt 0 ]; do [ "$1" = --dir ] && dir=$2; shift; done
{body}
"""
WRITE_ALL = """mkdir -p "$dir/GordieHoweCerts/Generated/P/ROMParams" "$dir/Check/Native/GordieHoweCheck/P"
mkdir -p "$dir/Check/Kernel/GordieHoweCheck/P/ROMParams"
printf %s '{text}' > "$dir/GordieHoweCerts/Generated/P/ROMParams/Plan.lean"
printf 'x' > "$dir/GordieHoweCerts/Generated/P/ROMParams/Cert.ghc"
printf 'x' > "$dir/GordieHoweCerts/Generated/P/ROMParams/A.cert"
printf 'x' > "$dir/Check/Native/GordieHoweCheck/P/ROMParams.lean"
printf 'x' > "$dir/Check/Kernel/GordieHoweCheck/P/ROMParams/Leaf.lean"
"""

CHOICES = """printf %s '{text}' > "$dir/GordieHoweCerts/Generated/P/ROMParams/Choices.lean"
"""
FAKE_PRINTER = """#!/bin/sh
# The fake printer (ROOT OUT): logs its arguments and directory, writes the figures.
echo "$PWD $*" >> "$(dirname "$0")/printer.log"
printf 'printed %s\\n' "$1" > "$2"
"""


class RegenerateTests(unittest.TestCase):
    def setUp(self):
        folder = tempfile.TemporaryDirectory()
        self.addCleanup(folder.cleanup)
        self.root = Path(folder.name)
        self.build = self.root / "build"
        self.formal = self.root / "formal"
        (self.build / "bench").mkdir(parents=True)
        self.formal.mkdir()

    def fake(self, body, name="fake"):
        path = self.build / "bench" / name
        path.write_text(FAKE.format(body=body))
        path.chmod(0o755)

    def run_it(self, check=False, case_list=(("narrow", "fake", ()),)):
        with contextlib.redirect_stdout(io.StringIO()) as out:
            status = re_exports.regenerate(self.build, self.formal, case_list=list(case_list),
                                           programs=PROGRAMS, check=check, jobs=1)
        return status, out.getvalue()

    def test_owner_reads_all_three_trees(self):
        for rel in ("GordieHoweCerts/Generated/P/ROMParams/Plan.lean",
                    "Check/Native/GordieHoweCheck/P/ROMParams.lean",
                    "Check/Kernel/GordieHoweCheck/P/ROMParams/Leaf.lean"):
            self.assertEqual(re_exports.owner(rel, PROGRAMS), "P/ROMParams")
        self.assertIsNone(re_exports.owner("GordieHoweCerts/Generated/Q/ROMParams/Plan.lean", PROGRAMS))

    def test_write_then_check_passes_and_excludes_raw_certificates(self):
        self.fake(WRITE_ALL.format(text=GOOD))
        self.assertEqual(self.run_it()[0], 0)
        generated = self.formal / "GordieHoweCerts/Generated/P/ROMParams"
        self.assertEqual((generated / "Plan.lean").read_text(), GOOD)
        self.assertTrue((generated / "Cert.ghc").is_file())
        self.assertFalse((generated / "A.cert").exists())
        self.assertTrue((self.formal / "Check/Kernel/GordieHoweCheck/P/ROMParams/Leaf.lean").is_file())
        self.assertEqual(self.run_it(check=True)[0], 0)

    def test_check_reports_difference_and_stale_file_without_writing(self):
        self.fake(WRITE_ALL.format(text=GOOD))
        self.run_it()
        plan = self.formal / "GordieHoweCerts/Generated/P/ROMParams/Plan.lean"
        stale = self.formal / "Check/Kernel/GordieHoweCheck/P/ROMParams/Old.lean"
        plan.write_text("edited")
        stale.write_text("old")
        status, output = self.run_it(check=True)
        self.assertEqual(status, 1)
        self.assertIn("differs: GordieHoweCerts/Generated/P/ROMParams/Plan.lean", output)
        self.assertIn("no longer exported: Check/Kernel/GordieHoweCheck/P/ROMParams/Old.lean", output)
        self.assertEqual(plan.read_text(), "edited")
        self.assertTrue(stale.exists())
        self.assertEqual(self.run_it()[0], 0)
        self.assertEqual(plan.read_text(), GOOD)
        self.assertFalse(stale.exists())

    def with_choices(self):
        """An export with figure choices: its Choices module beside its plan."""
        self.fake(WRITE_ALL.format(text=GOOD) + CHOICES.format(text=GOOD))

    def fake_printer(self):
        """A printer that writes `printed <module>` as the figures."""
        path = self.root / "printer"
        path.write_text(FAKE_PRINTER)
        path.chmod(0o755)
        return (str(path),)

    def test_printed_figures_are_kept_without_the_printer(self):
        self.with_choices()
        self.assertEqual(self.run_it()[0], 0)
        figures = self.formal / "GordieHoweCerts/Generated/P/ROMParams/Figures.lean"
        figures.write_text("printed earlier")
        self.assertEqual(self.run_it(check=True)[0], 0)
        self.assertEqual(self.run_it()[0], 0)
        self.assertEqual(figures.read_text(), "printed earlier")

    def test_printer_writes_then_checks_the_figures(self):
        self.with_choices()
        printer = self.fake_printer()
        with contextlib.redirect_stdout(io.StringIO()):
            status = re_exports.regenerate(self.build, self.formal, case_list=[("narrow", "fake", ())],
                                           programs=PROGRAMS, jobs=1, figures=True, printer=printer)
        self.assertEqual(status, 0)
        figures = self.formal / "GordieHoweCerts/Generated/P/ROMParams/Figures.lean"
        self.assertEqual(figures.read_text(), "printed GordieHoweCerts.Generated.P.ROMParams\n")
        # Run from formal/ with the module and the output path.
        self.assertEqual((self.root / "printer.log").read_text().splitlines()[0],
                         f"{self.formal} GordieHoweCerts.Generated.P.ROMParams "
                         f"{self.formal}/GordieHoweCerts/Generated/P/ROMParams/Figures.lean")
        with contextlib.redirect_stdout(io.StringIO()):
            status = re_exports.regenerate(self.build, self.formal, case_list=[("narrow", "fake", ())],
                                           programs=PROGRAMS, check=True, jobs=1, figures=True,
                                           printer=printer)
        self.assertEqual(status, 0)
        figures.write_text("edited")
        with contextlib.redirect_stdout(io.StringIO()) as out:
            status = re_exports.regenerate(self.build, self.formal, case_list=[("narrow", "fake", ())],
                                           programs=PROGRAMS, check=True, jobs=1, figures=True,
                                           printer=printer)
        self.assertEqual(status, 1)
        self.assertIn("differs (printed): GordieHoweCerts/Generated/P/ROMParams/Figures.lean",
                      out.getvalue())
        self.assertEqual(figures.read_text(), "edited")

    def test_wrong_provenance_is_rejected_without_masking(self):
        self.fake(WRITE_ALL.format(text="- C++ commit: `abc123`\n"))
        with self.assertRaisesRegex(RuntimeError, "C\\+\\+ commit abc123"):
            self.run_it()
        self.fake(WRITE_ALL.format(text='    runId := "other",\n'))
        with self.assertRaisesRegex(RuntimeError, "runId other"):
            self.run_it()
        self.assertEqual(re_exports.tracked_files(self.formal), [])

    def test_failed_export_writes_nothing(self):
        self.fake(WRITE_ALL.format(text=GOOD))
        self.fake("exit 3", name="broken")
        with self.assertRaisesRegex(RuntimeError, "export failed"):
            self.run_it(case_list=(("narrow", "fake", ()), ("narrow", "broken", ())))
        self.assertEqual(re_exports.tracked_files(self.formal), [])

    def test_two_exports_disagreeing_are_rejected(self):
        self.fake(WRITE_ALL.format(text=GOOD))
        self.fake(WRITE_ALL.format(text=GOOD + "more"), name="other")
        with self.assertRaisesRegex(RuntimeError, "disagree"):
            self.run_it(case_list=(("narrow", "fake", ()), ("narrow", "other", ())))

    def test_unexported_program_and_unowned_file_fail(self):
        self.fake('mkdir -p "$dir/GordieHoweCerts/Generated/Q/ROMParams"; '
                  'printf x > "$dir/GordieHoweCerts/Generated/Q/ROMParams/Plan.lean"')
        with self.assertRaisesRegex(RuntimeError, "no export of: P/ROMParams"):
            self.run_it()
        self.fake(WRITE_ALL.format(text=GOOD))
        unowned = self.formal / "GordieHoweCerts/Generated/Q/ROMParams/Plan.lean"
        unowned.parent.mkdir(parents=True)
        unowned.write_text("x")
        status, output = self.run_it(check=True)
        self.assertEqual(status, 1)
        self.assertIn("GordieHoweCerts/Generated/Q/ROMParams/Plan.lean", output)

    def test_listed_programs_match_the_checked_in_tree(self):
        formal = Path(__file__).resolve().parent.parent / "formal"
        generated = formal / "GordieHoweCerts/Generated"
        programs = {p.parent.relative_to(generated).as_posix() for p in generated.rglob("Plan.lean")}
        self.assertEqual(programs, set(re_exports.PROGRAMS))


class TestDataTests(unittest.TestCase):
    def test_module_prefix_is_rewritten_in_lean_files_only(self):
        with tempfile.TemporaryDirectory() as folder:
            export = Path(folder)
            for program in re_exports.TEST_DATA:
                base = export / re_exports.GENERATED / program / "QROMParams"
                for name in re_exports.TEST_DATA_FILES:
                    (base / name).parent.mkdir(parents=True, exist_ok=True)
                    (base / name).write_text(
                        f"import GordieHoweCerts.Generated.{program}.QROMParams.Program\n"
                        f"namespace GordieHowe.Generated.{program}.QROMParams\n")
            found = re_exports.test_data_files(export)
            self.assertEqual(len(found), 14 * 14)
            self.assertNotIn("Test/GordieHoweTest/Data/ModOperator/Plan.lean", found)
            lean = found["Test/GordieHoweTest/Data/ModOperator/Data.lean"].decode()
            self.assertIn("import GordieHoweTest.Data.ModOperator.Program\n", lean)
            self.assertIn("namespace GordieHowe.Generated.ModOperator.QROMParams\n", lean)
            ghc = found["Test/GordieHoweTest/Data/ModOperator/Cert.ghc"].decode()
            self.assertIn("GordieHoweCerts.Generated.ModOperator.QROMParams.Program", ghc)
            (export / re_exports.GENERATED / "ModOperator/QROMParams/Params.lean").unlink()
            with self.assertRaises(RuntimeError):
                re_exports.test_data_files(export)


if __name__ == "__main__":
    unittest.main()
