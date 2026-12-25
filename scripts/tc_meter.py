#!/usr/bin/env python3
"""What a line costs in today's checker and in the new one (CHECKER_REWRITE.md 10.22).

  python3 scripts/tc_meter.py BENCH [--summary FILE] [--work-dir DIR] [SOURCE ..]

BENCH is the executable of compiler-rust/benches/tc_units.rs. Each checker checks
the same parsed units once and eleven times under cachegrind; the difference, by
ten and by the lines, is what the check calls execute a line. The peak memory is
that of the run of one round less that of a run of none, without Valgrind.
SOURCE is a number of lines to generate or files that name no other unit.
"""
import argparse
import os
from pathlib import Path
import re
import subprocess
import sys

ROUNDS = 10
TOTAL = re.compile(r"I\s+refs:\s+([\d,]+)")


def instructions(bench, checker, rounds, sources, out_file):
    """The instructions of one run, and its lines."""
    run = subprocess.run(
        ["valgrind", "--tool=cachegrind", "--cache-sim=no", f"--cachegrind-out-file={out_file}",
         bench, checker, str(rounds), *sources],
        capture_output=True, text=True, timeout=900)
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
    args = parser.parse_args()
    args.work_dir.mkdir(parents=True, exist_ok=True)
    rows = ["| Checker | instructions a line | peak memory of a check, MB |", "|---|---:|---:|"]
    for checker in ["old", "new"]:
        counts = []
        for rounds in [1, 1 + ROUNDS]:
            out_file = args.work_dir / f"{checker}-{rounds}.cachegrind"
            count, lines = instructions(args.bench, checker, rounds, args.sources, out_file)
            counts.append(count)
        a_line = (counts[1] - counts[0]) / ROUNDS / lines
        memory = peak(args.bench, checker, 1, args.sources) - peak(args.bench, checker, 0, args.sources)
        rows.append(f"| {checker} | {a_line:,.0f} | {memory / 1e6:.1f} |")
    text = f"Checking {lines:,} lines ({', '.join(args.sources)}):\n\n" + "\n".join(rows) + "\n"
    print(text)
    if args.summary:
        with args.summary.open("a") as summary:
            summary.write(text)


if __name__ == "__main__":
    main()
