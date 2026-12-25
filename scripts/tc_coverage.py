#!/usr/bin/env python3
"""Measure the units the new checker declines, from full builds, by reason.

  python3 scripts/tc_coverage.py --rescript rewatch/target/debug/rescript --write
  python3 scripts/tc_coverage.py --rescript rewatch/target/debug/rescript
  python3 scripts/tc_coverage.py --corpus application=/path/to/project --write

Counts are actual checker entries, not a source-file census. Dependencies compiled
by a corpus count in that corpus, except the runtime, measured separately.

tc_coverage.txt has one line per corpus and reason: `<corpus> <reason> <count>`.
tc_coverage_units.txt has one per unit of a corpus of this repository:
`<corpus> <reason, or Checked> <path>`. Those are the units that were there when
the counts were written, so a file added since is known to be new. It fails only when

- a unit that was checked to its end declines now, whatever others gained, or
- a unit declines for a reason that has no line in tc_coverage.txt, of any corpus.

Everything else is printed as "record these", with the command that does, and
passes: a unit that is checked now, one that declines for another reason, a new
file. So several builders can gain units at once. A gain is held only once it is
recorded: a unit that is not listed as checked can be lost unseen. A unit that is
gone is not counted. A corpus outside the repository (`--corpus`) has counts only,
never paths, so only its reasons are held.
"""
import argparse
from collections import Counter
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
RECORD = re.compile(r"^debug: tc-(declined \w+|checked|refused|failed) (.+)$", re.MULTILINE)
CHECKED = "Checked"
# The variants of `Declined` (compiler-rust/src/tc/mod.rs), in their order;
# `tc::tests::the_ratchet_knows_every_reason` compares the two.
REASONS = [
    "Arity",
    "Expression",
    "RecordRest",
    "RepeatedField",
    "Jsx",
    "Template",
    "Dict",
    "Async",
    "Loop",
    "Raw",
    "Try",
    "VariantExpression",
    "ObjectExpression",
    "Coercion",
    "Newtype",
    "Pack",
    "Module",
    "RecursiveModule",
    "ModuleType",
    "Open",
    "Include",
    "Exception",
    "ExtensionItem",
    "WarningAttribute",
    "CalleeRule",
    "Interface",
    "GadtConstructor",
    "PrivateRow",
    "ExtensibleType",
    "Unboxed",
    "VariantRuntime",
    "InlineRecord",
    "RecordSpread",
    "VariantSpread",
    "Reexport",
    "PrivateType",
    "ObjectType",
    "PolyVariantType",
    "PolyType",
    "PackageType",
    "ExtensionType",
    "AbstractModule",
    "FunctorApplication",
    "AliasedLocalType",
    "MissingType",
    "ModulePath",
    "ExpansionLimit",
    "RecordAttribute",
    "RuntimeAnnotation",
    "FfiExternal",
    "DerivedItem",
]


def answers(output, exclude=None):
    """The answer of each unit, by path. O(bytes). A unit checked again (a
    diagnostic rerun) has one answer; an unknown reason, two answers, or a unit
    the new checker refuses in a build that succeeds are errors."""
    result = {}
    for answer, unit in RECORD.findall(output):
        kind, _, reason = answer.partition(" ")
        if kind == "checked":
            reason = CHECKED
        elif kind != "declined":
            raise ValueError(f"the new checker {kind} a unit of a build that succeeds: {unit}")
        elif reason not in REASONS:
            raise ValueError(f"unknown decline reason: {reason}")
        if result.setdefault(unit, reason) != reason:
            raise ValueError(f"two answers for {unit}: {result[unit]}, {reason}")
    if not result:
        raise ValueError("no checker entries: check executable and verbose logging")
    if exclude is not None:
        result = {unit: reason for unit, reason in result.items()
                  if not Path(unit).resolve().is_relative_to(exclude)}
    return result


def counts(units):
    """Units by reason; a checked unit has none."""
    return Counter(reason for reason in units.values() if reason != CHECKED)


def read_counts(path, writing=False):
    """The counts by corpus and reason. A reason the checker no longer has is an
    error, but not when `writing` the new counts: its line is what they replace."""
    result = {}
    for line in path.read_text().splitlines():
        corpus, reason, count = line.split()
        if writing and reason not in REASONS:
            continue
        if (corpus, reason) in result or reason not in REASONS or int(count) < 1:
            raise ValueError("invalid coverage baseline")
        result[corpus, reason] = int(count)
    return result


def read_units(path, writing=False):
    """The units that were there, by corpus: path to answer; `writing` as in
    `read_counts`."""
    result = {}
    for line in path.read_text().splitlines():
        corpus, reason, unit = line.split(" ", 2)
        if writing and reason not in (*REASONS, CHECKED):
            continue
        units = result.setdefault(corpus, {})
        if unit in units or reason not in (*REASONS, CHECKED):
            raise ValueError("invalid list of units")
        units[unit] = reason
    return result


def compare(before, before_units, corpus, measured):
    """What a corpus lost, and what else changed. Lost: (unit, Checked, reason) for
    one that was checked, (reason, 0, units) for a reason without a line. Changed:
    how many units went from one answer to another, or are new; for a corpus of
    which only the counts are known (`before_units` is None), the counts that
    differ. `before` has the counts of every corpus. O(units)."""
    known = {reason for _, reason in before}
    now = counts(measured)
    lost = [(reason, 0, count) for reason, count in sorted(now.items()) if reason not in known]
    if before_units is None:
        was = {reason: count for (label, reason), count in before.items() if label == corpus}
        return lost, [f"{reason} {was.get(reason, 0)} -> {now.get(reason, 0)}"
                      for reason in sorted(was.keys() | now.keys())
                      if was.get(reason, 0) != now.get(reason, 0)]
    moved = Counter()
    for unit, answer in sorted(measured.items()):
        was = before_units.get(unit, "new")
        if was == CHECKED != answer:
            lost.append((unit, CHECKED, answer))
        elif was != answer:
            moved[was, answer] += 1
    return lost, [f"{was} -> {answer}: {count}" for (was, answer), count in sorted(moved.items())]


def lines_of(units):
    return sum(Path(unit).read_bytes().count(b"\n") for unit in units)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rescript", type=Path, default=ROOT / "rewatch/target/release/rescript")
    parser.add_argument("--runtime", type=Path, default=ROOT / "packages/@rescript/runtime")
    parser.add_argument("--file", type=Path, default=ROOT / "compiler-rust/tc_coverage.txt")
    parser.add_argument("--corpus", action="append", metavar="LABEL=PATH")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    corpora = [entry.split("=", 1) for entry in args.corpus] if args.corpus else [
        ("runtime", str(args.runtime)), ("tests/tests", str(ROOT / "tests/tests"))]
    executable = str(args.rescript.resolve())
    env = dict(os.environ, RESCRIPT_CHECKER="new", RESCRIPT_FULL_BUILD="1",
               RESCRIPT_RUNTIME=str(args.runtime.resolve()), NO_COLOR="1")
    measured = {}
    for label, project in corpora:
        if not label or any(c.isspace() for c in label):
            raise ValueError("corpus label must be a nonempty word")
        build = subprocess.run([executable, "-vv", "build", str(Path(project).resolve())],
                               env=env, capture_output=True, text=True, timeout=300)
        if build.returncode:
            # Do not echo private source paths or diagnostics into a public report.
            raise ValueError(f"{label}: build failed with exit {build.returncode}")
        # Embedded runtime snapshots are optional. Do not let their availability
        # change a project count; runtime has its own measured corpus.
        runtime = args.runtime.resolve()
        exclude = None if Path(project).resolve() == runtime else runtime
        units = answers(build.stdout + build.stderr, exclude)
        for reason, count in sorted(counts(units).items()):
            print(f"{label} {reason} {count}")
        checked = [unit for unit, reason in units.items() if reason == CHECKED]
        print(f"{label}: {len(checked)} of {len(units)} units checked, "
              f"{lines_of(checked)} of {lines_of(units)} lines")
        if args.corpus is None:
            units = {Path(unit).resolve().relative_to(ROOT).as_posix(): reason
                     for unit, reason in units.items()}
        measured[label] = units
    before = read_counts(args.file, args.write) if args.file.exists() else {}
    listed = args.file.with_name(args.file.stem + "_units.txt")
    before_units = read_units(listed, args.write) if listed.exists() else {}
    if args.write:
        # Updating one corpus preserves the others, including an unavailable private corpus.
        before = {key: n for key, n in before.items() if key[0] not in measured}
        before.update({(label, reason): n for label, units in measured.items()
                       for reason, n in counts(units).items()})
        args.file.write_text("".join(f"{c} {r} {n}\n" for (c, r), n in sorted(before.items())))
        if args.corpus is None:
            before_units.update(measured)
            listed.write_text("".join(f"{c} {reason} {unit}\n" for c, units in sorted(before_units.items())
                                      for unit, reason in sorted(units.items())))
        return 0
    failed = changed = False
    for label, units in measured.items():
        lost, changes = compare(before, before_units.get(label), label, units)
        for what, was, now in lost:
            failed = True
            print(f"coverage regression: {label} {what} {was} -> {now}", file=sys.stderr)
        for change in changes:
            changed = True
            print(f"record these: {label} {change}")
    if changed:
        corpus = "".join(f" --corpus {label}=PATH" for label, _ in corpora) if args.corpus else ""
        print(f"with: python3 scripts/tc_coverage.py --rescript PATH{corpus} --write")
    return int(failed)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, OSError, subprocess.TimeoutExpired) as error:
        print(f"error: {error}", file=sys.stderr)
        sys.exit(2)
