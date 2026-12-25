#!/usr/bin/env python3
import unittest
from pathlib import Path
from tc_coverage import CHECKED, answers, counts, regressions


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

    def lost(self, units, known=True):
        return regressions(self.BEFORE, self.UNITS if known else None, "test", units)

    def test_what_is_as_it_was_or_better_passes(self):
        self.assertEqual(self.lost(self.UNITS), [])
        self.assertEqual(self.lost({**self.UNITS, "a": CHECKED, "c": CHECKED}), [])

    def test_a_new_file_does_not_fail(self):
        self.assertEqual(self.lost({**self.UNITS, "new": "Open", "newer": CHECKED}), [])

    def test_a_unit_that_was_there_fails(self):
        self.assertEqual(self.lost({**self.UNITS, "d": "Open"}), [
            ("d", CHECKED, "Open"), ("Open", 2, 3)])
        self.assertEqual(self.lost({**self.UNITS, "b": "Include"}), [("Include", 1, 2)])

    def test_a_removed_unit_hides_no_loss(self):
        units = {"b": "Open", "c": "Include", "d": "Open"}
        self.assertEqual(self.lost(units), [("d", CHECKED, "Open"), ("Open", 1, 2)])

    def test_a_gained_unit_hides_no_loss(self):
        self.assertEqual(self.lost({**self.UNITS, "a": CHECKED, "d": "Open"}),
                         [("d", CHECKED, "Open")])

    def test_a_new_reason_fails_whatever_the_unit(self):
        self.assertEqual(self.lost({**self.UNITS, "new": "Module"}), [("Module", 0, 1)])
        self.assertEqual(self.lost({**self.UNITS, "a": "Module"}), [("Module", 0, 1)])

    def test_a_corpus_without_paths_is_compared_by_its_counts(self):
        self.assertEqual(self.lost(self.UNITS, known=False), [])
        self.assertEqual(self.lost({**self.UNITS, "new": "Open"}, known=False), [("Open", 2, 3)])
        self.assertEqual(self.lost({**self.UNITS, "new": "Module"}, known=False), [("Module", 0, 1)])


if __name__ == "__main__":
    unittest.main()
