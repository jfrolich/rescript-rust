#!/usr/bin/env python3
"""Measure the units the new checker declines, from full builds, by reason.

  python3 scripts/tc_coverage.py --rescript rewatch/target/debug/rescript --write
  python3 scripts/tc_coverage.py --rescript rewatch/target/debug/rescript
  python3 scripts/tc_coverage.py --corpus application=/path/to/project --write

Counts are actual checker entries, not a source-file census. Dependencies compiled
by a corpus count in that corpus, except the runtime, measured separately.

tc_coverage.txt has one line per corpus and reason: `<corpus> <reason> <count>`.
tc_coverage_units.txt has one per unit of a corpus of this repository:
`<corpus> <reason, Checked or Compiled> <path>`. A unit is Compiled when its
JavaScript was made from what the new checker made of it, and Checked when that
checker accepted it and today's compiled it. Those are the units that were there when
the counts were written, so a file added since is known to be new. It fails only when

- a unit that was checked to its end declines now, or one that was compiled is not,
  whatever others gained,
- a unit declines for a reason, or is `General`, that has no line in tc_coverage.txt, of any corpus,
- the rest of the compiler refuses a unit the new checker accepted (`tc-left`), or
- with `--bsc`, the JavaScript of a compiled unit is not that of the OCaml compiler.
  Without `--bsc` this is not looked at, which is said. The default is the
  reference executable of the parity scripts, when it is there.
- a line of the two files names a reason the checker no longer has. This is said
  last, after the rest is compared as if the line were not there.

A unit with a derived plan that does not hold (`tc-general`) is offered again from its
general form, and that answer counts; one without another answer is General. How many
fell back is printed.

Everything else is printed as "record these", with the command that does, and
passes: a unit that is checked now, one that declines for another reason, a new
file. So several builders can gain units at once. A gain is held only once it is
recorded: a unit that is not listed as checked can be lost unseen. A unit that is
gone is not counted. A corpus outside the repository (`--corpus`) has counts only,
never paths, so only its reasons are held.
"""
import argparse
from collections import Counter
import contextlib
import json
import os
from pathlib import Path
import re
import sqlite3
import subprocess
import sys

ROOT = Path(__file__).resolve().parent.parent
RECORD = re.compile(r"^debug: tc-(declined \w+|checked|compiled|general|left|refused|failed) (.+)$", re.MULTILINE)
KEPT = re.compile(r"^debug: tc-kept (.+?): (.+)$", re.MULTILINE)
# A package with a namespace whose types only a constraint names.
COMPARED = "tests/checker_tests/constraint_of_a_package"
CHECKED = "Checked"
COMPILED = "Compiled"
# A plan of a derived item did not hold, and the unit has no other answer.
GENERAL = "General"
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
    "Coercion",
    "Newtype",
    "Pack",
    "Module",
    "RecursiveModule",
    "ModuleType",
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
]


def answers(output, exclude=None):
    """The answer of each unit, by path. O(bytes). A unit checked again (a
    diagnostic rerun) has one answer; an unknown reason, two answers, or a unit
    the new checker refuses in a build that succeeds are errors. So is one it
    accepts and the rest of the compiler refuses."""
    result = {}
    compiled = set()
    fallen = set()
    for answer, unit in RECORD.findall(output):
        kind, _, reason = answer.partition(" ")
        if kind == "compiled":
            compiled.add(unit)
            continue
        if kind == "general":
            fallen.add(unit)
            continue
        if kind == "left":
            raise ValueError(f"accepted by the new checker, refused by the rest: {unit}")
        if kind == "checked":
            reason = CHECKED
        elif kind != "declined":
            raise ValueError(f"the new checker {kind} a unit of a build that succeeds: {unit}")
        elif reason not in REASONS:
            raise ValueError(f"unknown decline reason: {reason}")
        if result.setdefault(unit, reason) != reason:
            raise ValueError(f"two answers for {unit}: {result[unit]}, {reason}")
    for unit in fallen:
        result.setdefault(unit, GENERAL)
    if not result:
        raise ValueError("no checker entries: check executable and verbose logging")
    for unit in compiled:
        if result.get(unit) != CHECKED:
            raise ValueError(f"compiled and not checked: {unit}")
        result[unit] = COMPILED
    if exclude is not None:
        result = {unit: reason for unit, reason in result.items()
                  if not Path(unit).resolve().is_relative_to(exclude)}
    return result


def kept(output, units):
    """Why the units that are checked and not compiled were not, by reason. O(bytes)."""
    reasons = {}
    for unit, reason in KEPT.findall(output):
        if units.get(unit) == CHECKED:
            reasons.setdefault(reason, set()).add(unit)
    return reasons


def fallen_back(output, units):
    """How many of `units` had a derived plan that did not hold. O(bytes)."""
    return len({unit for answer, unit in RECORD.findall(output)
                if answer == "general" and unit in units})


def counts(units):
    """Units by reason; a checked unit has none."""
    return Counter(reason for reason in units.values() if reason not in (CHECKED, COMPILED))


def read_counts(path, stale):
    """The counts by corpus and reason. A reason the checker no longer has is added to
    `stale`, and its line left out."""
    result = {}
    for line in path.read_text().splitlines():
        corpus, reason, count = line.split()
        if reason not in (*REASONS, GENERAL):
            stale.add(reason)
            continue
        if (corpus, reason) in result or int(count) < 1:
            raise ValueError(f"invalid coverage baseline: {line}")
        result[corpus, reason] = int(count)
    return result


def read_units(path, stale):
    """The units that were there, by corpus: path to answer; `stale` as in
    `read_counts`."""
    result = {}
    for line in path.read_text().splitlines():
        corpus, reason, unit = line.split(" ", 2)
        if reason not in (*REASONS, GENERAL, CHECKED, COMPILED):
            stale.add(reason)
            continue
        units = result.setdefault(corpus, {})
        if unit in units:
            raise ValueError(f"invalid list of units: {line}")
        units[unit] = reason
    return result


def compare(before, before_units, corpus, measured):
    """What a corpus lost, and what else changed. Lost: (unit, was, reason) for one that
    was checked and declines, or was compiled and is not, (reason, 0, units) for a reason without a line. Changed:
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
        if was == COMPILED != answer or was == CHECKED and answer not in (CHECKED, COMPILED):
            lost.append((unit, was, answer))
        elif was != answer:
            moved[was, answer] += 1
    return lost, [f"{was} -> {answer}: {count}" for (was, answer), count in sorted(moved.items())]


def outputs(project, unit):
    """The JavaScript files of a unit (`.res`), by the `package-specs` of its project,
    whose suffixes are all given."""
    specs = json.loads((project / "rescript.json").read_text())["package-specs"]
    found = []
    for spec in specs if isinstance(specs, list) else [specs]:
        source = Path(unit).resolve()
        if not spec["in-source"]:
            folder = {"commonjs": "js", "esmodule": "es6"}[spec["module"]]
            source = project / "lib" / folder / source.relative_to(project)
        found.append(source.with_suffix(spec["suffix"]))
    return found


def differing(ours):
    """The files, by path to content, that are not there or have another content now."""
    return sorted(path for path, content in ours.items()
                  if not path.exists() or path.read_bytes() != content)


def record(project):
    """What the finished build of a project recorded, by module: the items it read of each
    unit, its own items with their digests, and the modules that have an interface. A
    linear read of three tables."""
    path = project / "lib/rescript/rescript.sqlite"
    if not path.exists():
        raise ValueError(f"{project.name}: no record of the build")
    with contextlib.closing(sqlite3.connect(path)) as base:
        # A line is a unit, one digest of the items read of it, and their keys. The digest
        # is left out: it follows from the unit's own items, which are compared.
        reads = {(module, line.split("\t")[0]): line.split("\t")[2]
                 for module, data in base.execute("SELECT module, data FROM reads")
                 for line in data.splitlines() if line}
        items = {(module, line.split("\t")[0]): line.split("\t")[1]
                 for module, data in base.execute("SELECT module, data FROM items")
                 for line in data.splitlines() if line}
        interfaces = {module for path, module in base.execute("SELECT path, module FROM sources")
                      if path.endswith(".resi")}
    return reads, items, interfaces


def differing_records(old, new):
    """What an incremental build would decide differently after a build of the other checker:
    the reads and items that are not the same, and how many digests differ of interfaces.
    Those may: today's checker publishes a type variable of an interface as a link, which
    its digest counts (CHECKER_REWRITE 163)."""
    (reads, items, interfaces), (new_reads, new_items, _) = old, new
    wrong = [f"{module} reads {unit}: {reads.get(key)} and {new_reads.get(key)}"
             for key in sorted(reads.keys() | new_reads.keys())
             for module, unit in [key] if reads.get(key) != new_reads.get(key)]
    linked = 0
    for key in sorted(items.keys() | new_items.keys()):
        if items.get(key) == new_items.get(key):
            continue
        if key in items and key in new_items and key[0] in interfaces:
            linked += 1
        else:
            wrong.append(f"item {key[1]} of {key[0]}")
    return wrong, linked


def lines_of(units):
    return sum(Path(unit).read_bytes().count(b"\n") for unit in units)


def compared(executable, project, env, runtime):
    """Both checkers on every unit of a project that has a finished build of the old one.
    A unit whose published signature differs fails the build, and one that is not compiled
    again, or declines, is not compared. Two builds."""
    for checker in ("old", "both"):
        build = subprocess.run([executable, "-vv", "build", str(project)],
                               env=dict(env, RESCRIPT_CHECKER=checker),
                               capture_output=True, text=True, timeout=60)
        output = build.stdout + build.stderr
        if build.returncode:
            raise ValueError(f"{project.name}, checker {checker}: {output[-2000:]}")
    units = answers(output, runtime)
    missing = [path for path in project.rglob("*.res")
               if units.get(str(path)) not in (CHECKED, COMPILED)]
    if missing:
        raise ValueError(f"{project.name}: not compared: {', '.join(p.name for p in missing)}")
    print(f"{project.name}: {len(units)} units compared by both checkers")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--rescript", type=Path, default=ROOT / "rewatch/target/release/rescript")
    parser.add_argument("--runtime", type=Path, default=ROOT / "packages/@rescript/runtime")
    parser.add_argument("--file", type=Path, default=ROOT / "compiler-rust/tc_coverage.txt")
    parser.add_argument("--corpus", action="append", metavar="LABEL=PATH")
    parser.add_argument("--bsc", type=Path, default=ROOT / "_build/install/default/bin/bsc")
    parser.add_argument("--write", action="store_true")
    args = parser.parse_args()
    corpora = [entry.split("=", 1) for entry in args.corpus] if args.corpus else [
        ("runtime", str(args.runtime)), ("tests/tests", str(ROOT / "tests/tests"))]
    executable = str(args.rescript.resolve())
    env = dict(os.environ, RESCRIPT_CHECKER="new", RESCRIPT_FULL_BUILD="1",
               RESCRIPT_RUNTIME=str(args.runtime.resolve()), NO_COLOR="1")
    measured = {}
    records = {}
    javascript = {}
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
        compiled = [unit for unit, reason in units.items() if reason == COMPILED]
        checked = [unit for unit, reason in units.items() if reason in (CHECKED, COMPILED)]
        print(f"{label}: {len(checked)} of {len(units)} units checked, "
              f"{lines_of(checked)} of {lines_of(units)} lines; {len(compiled)} compiled")
        fallen = fallen_back(build.stdout + build.stderr, units)
        print(f"{label}: {fallen} units fell back from a derived plan to their general form")
        for reason, why in sorted(kept(build.stdout + build.stderr, units).items()):
            print(f"{label}: {len(why)} units, {lines_of(why)} lines checked and not compiled: {reason}")
        for unit in compiled:
            if unit.endswith(".res"):
                for path in outputs(Path(project).resolve(), unit):
                    javascript[path] = path.read_bytes()
        if args.corpus is None:
            units = {Path(unit).resolve().relative_to(ROOT).as_posix(): reason
                     for unit, reason in units.items()}
            records[label] = record(Path(project).resolve())
        measured[label] = units
    listed = args.file.with_name(args.file.stem + "_units.txt")

    def recorded(stale):
        return (read_counts(args.file, stale) if args.file.exists() else {},
                read_units(listed, stale) if listed.exists() else {})

    if args.write:
        # A line of a reason that is gone is what the new counts replace.
        before, before_units = recorded(set())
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
    if args.corpus is None:
        incremental = {name: value for name, value in env.items() if name != "RESCRIPT_FULL_BUILD"}
        compared(executable, ROOT / COMPARED, incremental, args.runtime.resolve())
        for label, project in corpora:
            subprocess.run([executable, "build", str(Path(project).resolve())],
                           env=dict(env, RESCRIPT_CHECKER="old"), check=True,
                           capture_output=True, timeout=300)
            old = record(Path(project).resolve())
            wrong, linked = differing_records(old, records[label])
            failed = failed or bool(wrong)
            for difference in wrong:
                print(f"another record than the old checker's: {label} {difference}", file=sys.stderr)
            print(f"{label}: {len(old[0])} units read and {len(old[1])} items recorded, "
                  f"{len(wrong)} differ; {linked} digests of interfaces differ")
    if args.corpus is None and args.bsc.exists():
        # After every build of ours, which removes what the OCaml one leaves. Ours go
        # first, so that a file the OCaml build does not write is not compared with itself.
        for path in javascript:
            path.unlink()
        for project in (args.runtime, ROOT / "packages/@rescript/belt", ROOT / "tests/tests"):
            subprocess.run([executable, "build-reference", "--bsc", str(args.bsc.resolve()),
                            str(project.resolve())], env=dict(env, RESCRIPT_CHECKER="old"),
                           check=True, capture_output=True, timeout=600)
        different = differing(javascript)
        for path in different:
            failed = True
            print(f"not the JavaScript of OCaml: {path.relative_to(ROOT)}", file=sys.stderr)
        print(f"JavaScript of {len(javascript)} files compared with OCaml's, "
              f"{len(different)} differ")
    else:
        print("The JavaScript was not compared with OCaml's: no --bsc")
    # Not before: a baseline that cannot be read hides nothing of the comparison above.
    stale = set()
    before, before_units = recorded(stale)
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
    if stale:
        failed = True
        print(f"stale coverage baseline: {args.file.name} or {listed.name} names reasons the "
              f"checker no longer has: {', '.join(sorted(stale))}; write it again", file=sys.stderr)
    return int(failed)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except (ValueError, OSError, subprocess.SubprocessError) as error:
        print(f"error: {error}", file=sys.stderr)
        sys.exit(2)
