#!/usr/bin/env python3
import contextlib
import io
import sqlite3
import tempfile
import unittest
from pathlib import Path
from unittest import mock
import tc_coverage
from tc_coverage import (CHECKED, COMPILED, answers, compare, counts, differing, differing_records,
                         fallen_back, kept, outputs,
                         read_counts, read_units, record)


def declined(reason, *units):
    return "\n".join(f"debug: tc-declined {reason} {unit}" for unit in units)


class CoverageTests(unittest.TestCase):
    def setUp(self):
        # Reasons of these tests alone: a slice that removes one of the checker's
        # changes nothing here.
        reasons = mock.patch.object(tc_coverage, "REASONS", ["Expression", "Include", "Module", "Raw"])
        reasons.start()
        self.addCleanup(reasons.stop)

    def test_counts_ten_thousand_entries(self):
        output = declined("Expression", *(f"unit{i}.res" for i in range(10000)))
        self.assertEqual(counts(answers(output)), {"Expression": 10000})

    def test_a_checked_unit_has_no_reason(self):
        units = answers("debug: tc-checked a.res\n" + declined("Raw", "b.res"))
        self.assertEqual(units, {"a.res": CHECKED, "b.res": "Raw"})
        self.assertEqual(counts(units), {"Raw": 1})

    def test_a_compiled_unit_was_checked(self):
        units = answers("debug: tc-checked a.res\ndebug: tc-compiled a.res\ndebug: tc-checked b.res")
        self.assertEqual(units, {"a.res": COMPILED, "b.res": CHECKED})
        self.assertEqual(counts(units), {})
        self.assertRaises(ValueError, answers, "debug: tc-compiled a.res\n" + declined("Raw", "a.res"))

    def test_why_a_unit_is_not_compiled(self):
        output = ("debug: tc-kept a.res: GenType\ndebug: tc-kept a.res: GenType\n"
                  "debug: tc-kept b.res: Warning\ndebug: tc-kept c.res: GenType")
        units = {"a.res": CHECKED, "b.res": CHECKED, "c.res": COMPILED}
        self.assertEqual(kept(output, units),
                         {"GenType": {"a.res"}, "Warning": {"b.res"}})

    def test_a_unit_that_falls_back(self):
        output = ("debug: tc-general a.res\ndebug: tc-checked a.res\ndebug: tc-general b.res\n"
                  "debug: tc-general c.res\n" + declined("Raw", "b.res", "d.res"))
        units = answers(output)
        self.assertEqual(units, {"a.res": CHECKED, "b.res": "Raw", "c.res": "General", "d.res": "Raw"})
        self.assertEqual(counts(units), {"Raw": 2, "General": 1})
        self.assertEqual(fallen_back(output, units), 3)

    def test_a_unit_the_rest_refuses_fails(self):
        self.assertRaisesRegex(ValueError, "refused by the rest: a.res why", answers,
                               "debug: tc-checked a.res\ndebug: tc-left a.res why")

    def test_a_unit_that_is_no_longer_compiled_fails(self):
        for now in (CHECKED, "Raw"):
            self.assertEqual(compare(self.BEFORE, {"d": COMPILED}, "test", {"d": now}),
                             ([("d", COMPILED, now)], []))
        self.assertEqual(self.compare({**self.UNITS, "d": COMPILED}), ([], ["Checked -> Compiled: 1"]))

    def test_the_javascript_of_a_unit(self):
        with tempfile.TemporaryDirectory() as directory:
            project = Path(directory).resolve()
            (project / "rescript.json").write_text(
                '{"package-specs": [{"module": "commonjs", "suffix": ".cjs", "in-source": false},'
                ' {"module": "esmodule", "suffix": ".mjs", "in-source": true}]}')
            files = outputs(project, project / "src/A.res")
            self.assertEqual(files, [project / "lib/js/src/A.cjs", project / "src/A.mjs"])
            for path in files:
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_bytes(b"1")
            ours = {path: path.read_bytes() for path in files}
            self.assertEqual(differing(ours), [])
            files[1].write_bytes(b"2")
            self.assertEqual(differing(ours), files[1:])
            files[0].unlink()
            self.assertEqual(differing(ours), files)

    def test_the_records_of_two_builds(self):
        def built(reads, items):
            with tempfile.TemporaryDirectory() as directory:
                project = Path(directory)
                self.assertRaises(ValueError, record, project)
                (project / "lib/rescript").mkdir(parents=True)
                with contextlib.closing(sqlite3.connect(project / "lib/rescript/rescript.sqlite")) as base:
                    base.executescript("CREATE TABLE sources (path, module);"
                                       "CREATE TABLE reads (module, data); CREATE TABLE items (module, data);")
                    base.executemany("INSERT INTO sources VALUES (?, ?)",
                                     [("A.res", "A"), ("A.resi", "A"), ("B.res", "B")])
                    base.executemany("INSERT INTO reads VALUES (?, ?)", reads.items())
                    base.executemany("INSERT INTO items VALUES (?, ?)", items.items())
                    base.commit()
                return record(project)

        old = built({"B": "A\t1\tv:x,t:t\nC\t2\tv:y"}, {"A": "v:x\t1\nt:t\t2", "B": "v:z\t3"})
        self.assertEqual(differing_records(old, old), ([], 0))
        # The digest of what was read, and those of an interface.
        new = built({"B": "A\t9\tv:x,t:t\nC\t2\tv:y"}, {"A": "v:x\t8\nt:t\t2", "B": "v:z\t3"})
        self.assertEqual(differing_records(old, new), ([], 1))
        # An item read of A less, a unit less, an item of A less, another digest of B.
        new = built({"B": "A\t1\tv:x"}, {"A": "v:x\t1", "B": "v:z\t4"})
        self.assertEqual(differing_records(old, new), (
            ["B reads A: v:x,t:t and v:x", "B reads C: v:y and None",
             "item t:t of A", "item v:z of B"], 0))

    def test_reruns_count_once(self):
        self.assertEqual(counts(answers(declined("Raw", "a.res", "a.res"))), {"Raw": 1})

    def test_runtime_snapshot_does_not_change_project_count(self):
        project = declined("Raw", "/project/A.res")
        runtime = declined("Raw", "/runtime/Int.res")
        self.assertEqual(answers(project, Path("/runtime")),
                         answers(project + "\n" + runtime, Path("/runtime")))
        self.assertEqual(counts(answers(runtime)), {"Raw": 1})

    def test_fail_closed(self):
        for output in ("", declined("Unknown", "a.res"), "debug: tc-refused a.res",
                       "debug: tc-failed a.res why",
                       declined("Raw", "a.res") + "\n" + declined("Include", "a.res"),
                       declined("Raw", "a.res") + "\ndebug: tc-checked a.res"):
            with self.assertRaises(ValueError, msg=output):
                answers(output)

    BEFORE = {("test", "Raw"): 2, ("test", "Include"): 1, ("other", "Module"): 9}
    UNITS = {"a": "Raw", "b": "Raw", "c": "Include", "d": CHECKED}

    def compare(self, units, known=True):
        return compare(self.BEFORE, self.UNITS if known else None, "test", units)

    def test_what_is_as_it_was_passes(self):
        self.assertEqual(self.compare(self.UNITS), ([], []))

    def test_a_lost_unit_fails(self):
        lost = [("d", CHECKED, "Raw")]
        self.assertEqual(self.compare({**self.UNITS, "d": "Raw"}), (lost, []))
        # Neither a gain nor a unit that is gone hides it.
        self.assertEqual(self.compare({**self.UNITS, "a": CHECKED, "d": "Raw"}),
                         (lost, ["Raw -> Checked: 1"]))
        self.assertEqual(self.compare({"b": "Raw", "c": "Include", "d": "Raw"}), (lost, []))

    def test_a_gained_unit_is_to_be_recorded(self):
        self.assertEqual(self.compare({**self.UNITS, "a": CHECKED, "b": CHECKED}),
                         ([], ["Raw -> Checked: 2"]))

    def test_a_moved_unit_is_to_be_recorded(self):
        self.assertEqual(self.compare({**self.UNITS, "b": "Include"}), ([], ["Raw -> Include: 1"]))
        # Known, though not of this corpus.
        self.assertEqual(self.compare({**self.UNITS, "b": "Module"}), ([], ["Raw -> Module: 1"]))

    def test_a_new_file_is_to_be_recorded(self):
        self.assertEqual(self.compare({**self.UNITS, "new": "Raw", "newer": CHECKED}),
                         ([], ["new -> Checked: 1", "new -> Raw: 1"]))

    def test_an_unknown_reason_fails_whatever_the_unit(self):
        for unit in ("new", "a"):
            lost, _ = self.compare({**self.UNITS, unit: "Try"})
            self.assertEqual(lost, [("Try", 0, 1)])

    def test_a_corpus_without_paths_has_its_reasons_held(self):
        self.assertEqual(self.compare(self.UNITS, known=False), ([], []))
        self.assertEqual(self.compare({**self.UNITS, "new": "Raw"}, known=False), ([], ["Raw 2 -> 3"]))
        self.assertEqual(self.compare({**self.UNITS, "new": "Try"}, known=False),
                         ([("Try", 0, 1)], ["Try 0 -> 1"]))

    def test_a_removed_reason_is_left_out_and_named(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "listed"
            for read, last, kept in ((read_counts, "2", {("test", "Raw"): 2}),
                                     (read_units, "a.res", {"test": {"a.res": "Raw"}})):
                path.write_text(f"test Raw {last}\ntest Removed {last}\n")
                stale = set()
                self.assertEqual(read(path, stale), kept)
                self.assertEqual(stale, {"Removed"})
                path.write_text(f"test Raw {last}\ntest Raw {last}\n")
                self.assertRaisesRegex(ValueError, "invalid .*: test Raw", read, path, set())

    # A project has one unit, compiled by the new checker; the OCaml build writes `$OCAML`.
    COMPILER = """#!/bin/sh
for project; do :; done
case "$1" in
  -vv) echo ours > "$project/A.mjs"
       echo "debug: tc-checked $project/A.res"; echo "debug: tc-compiled $project/A.res" ;;
  build-reference) echo "$OCAML" > "$project/A.mjs" ;;
esac
"""

    def run_main(self, ocaml, units, *flags):
        """The exit code and the output of the script on a repository of four projects,
        whose list of units is `units`."""
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            for project in ("packages/@rescript/runtime", "packages/@rescript/belt", "tests/tests",
                            tc_coverage.COMPARED):
                (root / project).mkdir(parents=True)
                (root / project / "A.res").write_text("let a = 1\n")
                (root / project / "rescript.json").write_text(
                    '{"package-specs": {"module": "esmodule", "suffix": ".mjs", "in-source": true}}')
                (root / project / "lib/rescript").mkdir(parents=True)
                with contextlib.closing(sqlite3.connect(
                        root / project / "lib/rescript/rescript.sqlite")) as base:
                    base.executescript("CREATE TABLE sources (path, module);"
                                       "CREATE TABLE reads (module, data); CREATE TABLE items (module, data);")
            (root / "compiler-rust").mkdir()
            (root / "compiler-rust/tc_coverage.txt").write_text("")
            listed = root / "compiler-rust/tc_coverage_units.txt"
            listed.write_text(units)
            compiler = root / "rescript"
            compiler.write_text(self.COMPILER)
            compiler.chmod(0o755)
            output = io.StringIO()
            with mock.patch.object(tc_coverage, "ROOT", root), \
                    mock.patch.dict("os.environ", OCAML=ocaml), \
                    mock.patch("sys.argv", ["", "--rescript", str(compiler), "--bsc", str(compiler), *flags]), \
                    contextlib.redirect_stdout(output), contextlib.redirect_stderr(output):
                code = tc_coverage.main()
            return code, output.getvalue(), listed.read_text()

    UNIT = "tests/tests Compiled tests/tests/A.res\nruntime Compiled packages/@rescript/runtime/A.res\n"

    def test_a_stale_baseline_is_told_after_the_comparison(self):
        stale = self.UNIT + "tests/tests Removed tests/tests/B.res\n"
        code, output, _ = self.run_main("ours", self.UNIT)
        self.assertEqual((code, "stale" in output), (0, False), output)
        code, output, _ = self.run_main("ours", stale)
        self.assertEqual(code, 1, output)
        self.assertIn("JavaScript of 2 files compared with OCaml's, 0 differ", output)
        self.assertRegex(output.splitlines()[-1], "^stale coverage baseline: .*: Removed;")
        code, output, _ = self.run_main("another", stale)
        self.assertEqual(code, 1, output)
        self.assertIn("not the JavaScript of OCaml: tests/tests/A.mjs", output)
        self.assertRegex(output.splitlines()[-1], "^stale coverage baseline")
        code, output, listed = self.run_main("ours", stale, "--write")
        self.assertEqual((code, "Removed" in listed), (0, False), output)


if __name__ == "__main__":
    unittest.main()
