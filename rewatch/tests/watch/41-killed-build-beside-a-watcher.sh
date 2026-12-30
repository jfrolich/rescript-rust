#!/usr/bin/env bash
# A watcher runs. A build of another project is killed after it wrote JavaScript
# of a package both use, and the edit is undone, so the watcher finds the source
# and the record as they were. The JavaScript is not.
# On macOS a save of a file that was made a moment ago is reported as a new file,
# which has the watcher read everything: there this passes without the repair.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source "$here/../utils.sh"
case "$REWATCH_EXECUTABLE" in
  *rescript-ocaml.exe|*rescript-ocaml.js)
    echo 'The build record is that of the Rust executable.'
    exit 0
    ;;
esac
bold "Test: A build that is killed beside a watcher"

root=$(cd "$(mktemp -d)" && pwd -P)
holder=''
builder=''
watcher=''
stop() {
  if [[ -n $1 ]]; then
    kill -9 "$1" 2>/dev/null || true
    wait "$1" 2>/dev/null || true
  fi
}
trap 'stop "$holder"; stop "$builder"; stop "$watcher"; rm -r "$root"' EXIT
fail() {
  tail -n 30 "$root/watch.log"
  error "$1"
  exit 1
}
src="$root/watched/shared/src"
mkdir -p "$src"
printf '{"name":"shared","sources":"src","compiler-flags":["-bs-cross-module-opt"]}\n' > "$root/watched/shared/rescript.json"
printf 'let value = true\n' > "$src/Value.res"
printf 'let user = () => Value.value ? "old" : "new"\n' > "$src/User.res"
# Two projects that compile the package to the same files.
project() {
  mkdir -p "$root/$1/src" "$root/$1/node_modules"
  ln -s "$root/watched/shared" "$root/$1/node_modules/shared"
  printf '{"name":"%s","sources":"src","dependencies":["shared"],"package-specs":{"module":"esmodule","in-source":true},"suffix":".mjs"}\n' \
    "$1" > "$root/$1/rescript.json"
  printf 'Console.log(User.user())\n' > "$root/$1/src/Main.res"
}
project watched
project other
"$REWATCH_EXECUTABLE" build "$root/other" > "$root/out" 2>&1 || { cat "$root/out"; error 'The other project does not build'; exit 1; }
"$REWATCH_EXECUTABLE" watch "$root/watched" > "$root/watch.log" 2>&1 &
watcher=$!
wait_for_pattern "$root/watch.log" 'Finished' 30 || fail 'The watcher did not build'
wait_for_file_gone "$root/watched/lib/rescript/build.lock" 30 || fail 'The watcher did not record its build'
grep -q 'return "old";' "$src/User.mjs" || fail 'The value is not inlined, so this shows nothing'

# Somebody else has the write lock of the record: the build cannot end. The
# watcher stands still until it has the locks and the edit is compiled.
python3 - "$root/watched/shared/lib/rescript/rescript.sqlite" "$root/held" << 'PY' &
import sqlite3, sys, time
connection = sqlite3.connect(sys.argv[1], isolation_level=None)
connection.execute("BEGIN IMMEDIATE")
open(sys.argv[2], "w").close()
time.sleep(120)
PY
holder=$!
wait_for_file "$root/held" 30 || fail 'The record could not be held'
kill -STOP "$watcher"
cp -p "$src/Value.res" "$root/Value.res"
printf 'let value = false\n' > "$src/Value.res"
"$REWATCH_EXECUTABLE" build "$root/other" > "$root/out" 2>&1 &
builder=$!
wait_for_pattern "$src/User.mjs" 'return "new";' 30 || { cat "$root/out"; fail 'The edit was not compiled'; }
kill -0 "$builder" 2>/dev/null || { cat "$root/out"; fail 'The build ended before it was killed'; }
stop "$builder"
builder=''
stop "$holder"
holder=''
cp -p "$root/Value.res" "$src/Value.res"
kill -CONT "$watcher"

# An event may say nothing new to the watcher; an edit of its own always does.
printf 'Console.log2(User.user(), 1)\n' > "$root/watched/src/Main.res"
wait_for_pattern "$root/watched/src/Main.mjs" ', 1)' 30 || fail 'The watcher did not build the next edit'
wait_for_pattern "$src/User.mjs" 'return "old";' 10 || fail 'User.mjs is of the edit that was undone'
success "The watcher compiles what the killed build wrote"
