#!/usr/bin/env bash
# Random edits of a package between the builds of three projects that use it
# (see `fixtures/random_roots.py`).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source "$here/../utils.sh"
case "$REWATCH_EXECUTABLE" in
  *rescript-ocaml.exe|*rescript-ocaml.js)
    echo 'The build record is that of the Rust executable.'
    exit 0
    ;;
esac
bold "Test: Random edits of a package that three projects use"

work=$(mktemp -d)
trap 'rm -r "$work"' EXIT
# Each finds two or more of the faults that were put into the record on purpose.
seeds=(5 41 52 56 58)
if python3 "$here/../fixtures/random_roots.py" "$REWATCH_EXECUTABLE" "$work" "${seeds[@]}"; then
  success "Every build left the files of a fresh copy"
else
  error "A build left other files than a fresh copy"
  exit 1
fi
