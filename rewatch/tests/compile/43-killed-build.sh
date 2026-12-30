#!/usr/bin/env bash
# A build is killed after it wrote JavaScript and before it wrote its record, and
# then the edit is undone. The next build compiles what the killed one may have
# written, for every project.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source "$here/../utils.sh"
case "$REWATCH_EXECUTABLE" in
  *rescript-ocaml.exe|*rescript-ocaml.js)
    echo 'The build record is that of the Rust executable.'
    exit 0
    ;;
esac
bold "Test: A build that is killed after it wrote JavaScript"

root=$(mktemp -d)
holder=''
builder=''
stop() {
  if [[ -n $1 ]]; then
    kill -9 "$1" 2>/dev/null || true
    wait "$1" 2>/dev/null || true
  fi
}
trap 'stop "$holder"; stop "$builder"; rm -r "$root"' EXIT
fail() {
  cat "$root/out"
  error "$1"
  exit 1
}
src="$root/shared/src"
mkdir -p "$src"
printf '{"name":"shared","sources":"src","compiler-flags":["-bs-cross-module-opt"]}\n' > "$root/shared/rescript.json"
printf 'let value = true\n' > "$src/Value.res"
printf 'let user = () => Value.value ? "old" : "new"\n' > "$src/User.res"
printf 'let other = 1\n' > "$src/Other.res"
project() {
  mkdir -p "$root/$1/src" "$root/$1/node_modules"
  ln -s ../../shared "$root/$1/node_modules/shared"
  printf '{"name":"%s","sources":"src","dependencies":["shared"],"package-specs":{"module":"%s","in-source":true},"suffix":"%s"}\n' \
    "$1" "$2" "$3" > "$root/$1/rescript.json"
  printf 'Console.log(User.user())\n' > "$root/$1/src/Main.res"
}
project first esmodule .mjs
project second commonjs .cjs
build() {
  (cd "$root/$1" && "$REWATCH_EXECUTABLE" build > "$root/out" 2>&1) || fail "$1 does not build"
}
# killed PROJECT SUFFIX: a build of the edited value that never records it.
# Somebody else has the write lock of the record, so the build waits for it.
killed() {
  rm -f "$root/held"
  python3 - "$root/shared/lib/rescript/rescript.sqlite" "$root/held" << 'PY' &
import sqlite3, sys, time
connection = sqlite3.connect(sys.argv[1], isolation_level=None)
connection.execute("BEGIN IMMEDIATE")
open(sys.argv[2], "w").close()
time.sleep(120)
PY
  holder=$!
  wait_for_file "$root/held" 30 || fail 'The record could not be held'
  cp -p "$src/Value.res" "$root/Value.res"
  printf 'let value = false\n' > "$src/Value.res"
  (cd "$root/$1" && exec "$REWATCH_EXECUTABLE" build > "$root/out" 2>&1) &
  builder=$!
  wait_for_pattern "$src/User.$2" 'return "new";' 30 || fail "$1: the edit was not compiled"
  kill -0 "$builder" 2>/dev/null || fail "$1: the build ended before it was killed"
  stop "$builder"
  builder=''
  stop "$holder"
  holder=''
  # The time too: every input is as the record has it.
  cp -p "$root/Value.res" "$src/Value.res"
}
expect() {
  grep -q 'return "old";' "$src/User.$1" || fail "$2: User.$1 is of the text that was undone"
}

build first
build second
killed first mjs
build first
expect mjs 'The same project'
# Value, User and the project's own Main, not Other.
grep -q 'Compiled 3 modules' "$root/out" || fail 'Not only the modules of the killed build were compiled'
build first
grep -q 'Compiled 0 modules' "$root/out" || fail 'A build without changes compiled'
[[ ! -e "$root/shared/lib/rescript/unfinished" ]] || fail 'The note of the killed build is still there'
success "The modules that a killed build wrote are compiled again"

killed second cjs
build first
build first
grep -q 'Compiled 0 modules' "$root/out" || fail 'A build without changes compiled'
build second
expect cjs 'After a build of the other project'
expect mjs 'After a build of the other project'
build second
grep -q 'Compiled 0 modules' "$root/out" || fail 'A build without changes compiled'
success "Also when the other project builds first"

# A record that can be neither written nor removed, as on a disk that fails: a
# folder stands in its place. Afterwards the record from before is there again.
record="$root/shared/lib/rescript/rescript.sqlite"
build first
cp -p "$record" "$root/record"
cp -p "$src/Value.res" "$root/Value.res"
rm "$record"
mkdir "$record"
printf 'let value = false\n' > "$src/Value.res"
build first
grep -q 'Could not record the build state of shared' "$root/out" || fail 'The record was written'
grep -q 'return "new";' "$src/User.mjs" || fail 'The edit was not compiled'
rmdir "$record"
cp -p "$root/record" "$record"
cp -p "$root/Value.res" "$src/Value.res"
build first
expect mjs 'After a build that could not write its record'
success "Also after a build that could not write its record"
