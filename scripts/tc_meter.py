#!/usr/bin/env python3
"""What a line costs in today's checker and in the new one (CHECKER_REWRITE.md 10.22).

  python3 scripts/tc_meter.py BENCH [--first SOURCE,..] [--summary FILE] [--work-dir DIR] [SOURCE ..]

BENCH is the executable of compiler-rust/benches/tc_units.rs. Each checker checks
the same parsed units once and eleven times under cachegrind; the difference, by
ten and by the lines, is what the check calls execute a line. The peak memory is
that of the run of one round less that of a run of none, without Valgrind.
SOURCE is a number of lines to generate, `over:LINES` for a unit that uses another,
`calls:KIND:LINES` for lines that are one kind of call each (`CALLS` of the bench), or a
file that names no other unit. A source a checker does not accept has no row, and the
run fails after the others. Each gets rows of its own; `--together` is one table of all.
`--first` names those of the sources that also run without a round. A second table then
has what the first check of a unit executes beyond a later one, in user instructions:
the reads of the units it names, and the tables that grow. What is made before the first
round is not in it but in a column of its own: the new checker's worker.
The two do not do the same work: benches/tc_units.rs says what differs.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

ROUNDS = 10
TOTAL = re.compile(r"I\s+refs:\s+([\d,]+)")


class Refused(Exception):
    """A checker did not accept a source, so it has no cost."""


def instructions(bench, checker, rounds, sources, out_file):
    """The instructions of one run, and its lines. `Refused` for a unit it does not accept."""
    run = subprocess.run(
        ["valgrind", "--tool=cachegrind", "--cache-sim=no", f"--cachegrind-out-file={out_file}",
         bench, checker, str(rounds), *sources],
        capture_output=True, text=True, timeout=900)
    if "does not accept unit" in run.stderr:
        said = [line for line in run.stderr.splitlines() if line.startswith("Declined(")]
        raise Refused(f"{checker} does not accept {' '.join(sources)}: {' '.join(said) or 'an error'}")
    found = TOTAL.search(run.stderr)
    if run.returncode or not found:
        raise RuntimeError(f"{checker} failed:\n{run.stderr[-2000:]}")
    return int(found[1].replace(",", "")), int(run.stdout)


def peak(bench, checker, rounds, sources):
    """The peak resident memory of one run, in the unit of the system."""
    child = subprocess.Popen([bench, checker, str(rounds), *sources], stdout=subprocess.DEVNULL)
    _, status, usage = os.wait4(child.pid, 0)
    child.returncode = os.waitstatus_to_exitcode(status)
    if child.returncode:
        raise RuntimeError(f"{checker} failed with exit {child.returncode}")
    return usage.ru_maxrss * (1 if sys.platform == "darwin" else 1024)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("bench")
    parser.add_argument("sources", nargs="*", default=["10000"])
    parser.add_argument("--summary", type=Path)
    parser.add_argument("--work-dir", type=Path, default=Path("."))
    parser.add_argument("--together", action="store_true")
    parser.add_argument("--first", default="", help="sources of which the first check is measured too")
    args = parser.parse_args()
    args.work_dir.mkdir(parents=True, exist_ok=True)
    text = "| Source | lines | checker | instructions a line | peak memory of a check, MB |\n"
    text += "|---|---:|---|---:|---:|\n"
    firsts = [source for source in args.first.split(",") if source]
    if unknown := set(firsts) - set(args.sources):
        parser.error(f"--first names no source: {' '.join(sorted(unknown))}")
    if firsts and args.together:
        parser.error("--first is for sources measured one by one")
    first_text = ""
    refused = []
    for index, sources in enumerate([args.sources] if args.together else [[s] for s in args.sources]):
        first = not args.together and sources[0] in firsts
        set_up = {}
        for checker in ["old", "new"]:
            counts = []
            try:
                for rounds in [0, 1, 1 + ROUNDS] if first else [1, 1 + ROUNDS]:
                    out_file = args.work_dir / f"{index}-{checker}-{rounds}.cachegrind"
                    count, lines = instructions(args.bench, checker, rounds, sources, out_file)
                    counts.append(count)
            except Refused as why:
                refused.append(str(why))
                continue
            later = (counts[-1] - counts[-2]) / ROUNDS
            a_line = later / lines
            memory = peak(args.bench, checker, 1, sources) - peak(args.bench, checker, 0, sources)
            name = f"{len(sources)} sources" if len(sources) > 1 else Path(sources[0]).name
            text += f"| {name} | {lines:,} | {checker} | {a_line:,.0f} | {memory / 1e6:.1f} |\n"
            if first:
                set_up[checker] = counts[0]
                # Both parse the source and compile the units it names; only `new` makes a worker.
                made = f"{set_up['new'] - set_up['old']:,}" if checker == "new" and "old" in set_up else ""
                check = counts[1] - counts[0]
                first_text += f"| {name} | {checker} | {made} | {check:,} | {later:,.0f} | {check - later:,.0f} |\n"
    text += """
`old` also builds the typed tree and counts uses for warnings; `new` keeps only the types.
`old` makes its contexts and environments for each check, `new` keeps its worker. Publishing,
the conversion of published units and the first read of a unit are in neither.
"""
    if first_text:
        text += """
| Source | checker | making the worker | first check of the unit | a later one | first use |
|---|---|---:|---:|---:|---:|
""" + first_text + """
Instructions of a whole unit. The first use is the first check less a later one.
"""
    print(text)
    if args.summary:
        with args.summary.open("a") as summary:
            summary.write(text)
    if refused:
        sys.exit("\n".join(refused))


if __name__ == "__main__":
    main()
