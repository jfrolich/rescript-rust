#!/usr/bin/env python3
import tempfile
import unittest
from pathlib import Path
from tc_coverage import (CHECKED, COMPILED, answers, compare, counts, differing,
                         fallen_back, outputs,
                         read_counts, read_units)


def declined(reason, *units):
    return "\n".join(f"debug: tc-declined {reason} {unit}" for unit in units)


class CoverageTests(unittest.TestCase):
    def test_counts_ten_thousand_entries(self):
        output = declined("Expression", *(f"unit{i}.res" for i in range(10000)))
        self.assertEqual(counts(answers(output)), {"Expression": 10000})

    def test_a_checked_unit_has_no_reason(self):
        units = answers("debug: tc-checked a.res\n" + declined("Open", "b.res"))
        self.assertEqual(units, {"a.res": CHECKED, "b.res": "Open"})
        self.assertEqual(counts(units), {"Open": 1})

    def test_a_compiled_unit_was_checked(self):
        units = answers("debug: tc-checked a.res\ndebug: tc-compiled a.res\ndebug: tc-checked b.res")
        self.assertEqual(units, {"a.res": COMPILED, "b.res": CHECKED})
        self.assertEqual(counts(units), {})
        self.assertRaises(ValueError, answers, "debug: tc-compiled a.res\n" + declined("Open", "a.res"))

    def test_a_unit_that_falls_back(self):
        output = ("debug: tc-general a.res\ndebug: tc-checked a.res\ndebug: tc-general b.res\n"
                  "debug: tc-general c.res\n" + declined("Open", "b.res", "d.res"))
        units = answers(output)
        self.assertEqual(units, {"a.res": CHECKED, "b.res": "Open", "c.res": "General", "d.res": "Open"})
        self.assertEqual(counts(units), {"Open": 2, "General": 1})
        self.assertEqual(fallen_back(output, units), 3)

    def test_a_unit_the_rest_refuses_fails(self):
        self.assertRaisesRegex(ValueError, "refused by the rest: a.res why", answers,
                               "debug: tc-checked a.res\ndebug: tc-left a.res why")

    def test_a_unit_that_is_no_longer_compiled_fails(self):
        for now in (CHECKED, "Open"):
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

    def test_reruns_count_once(self):
        self.assertEqual(counts(answers(declined("Open", "a.res", "a.res"))), {"Open": 1})

    def test_runtime_snapshot_does_not_change_project_count(self):
        project = declined("Open", "/project/A.res")
        runtime = declined("Open", "/runtime/Int.res")
        self.assertEqual(answers(project, Path("/runtime")),
                         answers(project + "\n" + runtime, Path("/runtime")))
        self.assertEqual(counts(answers(runtime)), {"Open": 1})

    def test_fail_closed(self):
        for output in ("", declined("Unknown", "a.res"), "debug: tc-refused a.res",
                       "debug: tc-failed a.res why",
                       declined("Open", "a.res") + "\n" + declined("Include", "a.res"),
                       declined("Open", "a.res") + "\ndebug: tc-checked a.res"):
            with self.assertRaises(ValueError, msg=output):
                answers(output)

    BEFORE = {("test", "Open"): 2, ("test", "Include"): 1, ("other", "Module"): 9}
    UNITS = {"a": "Open", "b": "Open", "c": "Include", "d": CHECKED}

    def compare(self, units, known=True):
        return compare(self.BEFORE, self.UNITS if known else None, "test", units)

    def test_what_is_as_it_was_passes(self):
        self.assertEqual(self.compare(self.UNITS), ([], []))

    def test_a_lost_unit_fails(self):
        lost = [("d", CHECKED, "Open")]
        self.assertEqual(self.compare({**self.UNITS, "d": "Open"}), (lost, []))
        # Neither a gain nor a unit that is gone hides it.
        self.assertEqual(self.compare({**self.UNITS, "a": CHECKED, "d": "Open"}),
                         (lost, ["Open -> Checked: 1"]))
        self.assertEqual(self.compare({"b": "Open", "c": "Include", "d": "Open"}), (lost, []))

    def test_a_gained_unit_is_to_be_recorded(self):
        self.assertEqual(self.compare({**self.UNITS, "a": CHECKED, "b": CHECKED}),
                         ([], ["Open -> Checked: 2"]))

    def test_a_moved_unit_is_to_be_recorded(self):
        self.assertEqual(self.compare({**self.UNITS, "b": "Include"}), ([], ["Open -> Include: 1"]))
        # Known, though not of this corpus.
        self.assertEqual(self.compare({**self.UNITS, "b": "Module"}), ([], ["Open -> Module: 1"]))

    def test_a_new_file_is_to_be_recorded(self):
        self.assertEqual(self.compare({**self.UNITS, "new": "Open", "newer": CHECKED}),
                         ([], ["new -> Checked: 1", "new -> Open: 1"]))

    def test_an_unknown_reason_fails_whatever_the_unit(self):
        for unit in ("new", "a"):
            lost, _ = self.compare({**self.UNITS, unit: "Try"})
            self.assertEqual(lost, [("Try", 0, 1)])

    def test_a_corpus_without_paths_has_its_reasons_held(self):
        self.assertEqual(self.compare(self.UNITS, known=False), ([], []))
        self.assertEqual(self.compare({**self.UNITS, "new": "Open"}, known=False), ([], ["Open 2 -> 3"]))
        self.assertEqual(self.compare({**self.UNITS, "new": "Try"}, known=False),
                         ([("Try", 0, 1)], ["Try 0 -> 1"]))

    def test_a_removed_reason_does_not_stop_the_new_counts(self):
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "listed"
            for read, last, kept in ((read_counts, "2", {("test", "Open"): 2}),
                                     (read_units, "a.res", {"test": {"a.res": "Open"}})):
                path.write_text(f"test Open {last}\ntest Removed {last}\n")
                self.assertRaises(ValueError, read, path)
                self.assertEqual(read(path, writing=True), kept)


if __name__ == "__main__":
    unittest.main()
