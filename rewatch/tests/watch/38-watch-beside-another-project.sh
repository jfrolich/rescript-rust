#!/usr/bin/env bash
# A watcher keeps what it read of the record of each package. Another project
# that uses a package writes that record too: what the watcher compiles is not
# done for it, and the other way round.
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
bold "Test: A project that builds beside the watcher of another one"

work=$(cd "$(mktemp -d)" && pwd -P)
log="$work/watch.log"
pid=''
trap 'status=$?; if [[ $status != 0 ]]; then tail -n 40 "$log"; fi; if [[ -n $pid ]]; then kill "$pid" 2>/dev/null || true; wait "$pid" 2>/dev/null || true; fi; rm -r "$work"' EXIT

mkdir -p "$work/watched/shared/src"
cd "$work/watched"
printf '{"name":"shared","sources":"src"}\n' > shared/rescript.json
# project FOLDER NAME MODULE SUFFIX
project() {
  mkdir -p "$1/src" "$1/node_modules"
  ln -s "$work/watched/shared" "$1/node_modules/shared"
  printf '{"name":"%s","sources":"src","dependencies":["shared"],"package-specs":{"module":"%s","in-source":true},"suffix":"%s"}\n' \
    "$2" "$3" "$4" > "$1/rescript.json"
  printf 'Console.log(Shared.value)\n' > "$1/src/Main$2.res"
}
project . watched esmodule .mjs
project "$work/other" other commonjs .cjs
value=0
edit() {
  value=$((value + 1))
  printf 'let value = %s\n' "$value" > shared/src/Shared.res
}
fail() {
  error "$1"
  exit 1
}
build_other() {
  (cd "$work/other" && "$REWATCH_EXECUTABLE" build > "$work/out" 2>&1) || { cat "$work/out"; fail "$1: the other project does not build"; }
}
watched_has_it() {
  wait_for_pattern shared/src/Shared.mjs "value = $value;" 30 || fail "$1: the watcher did not compile the edit"
}
other_has_it() {
  grep -q "value = $value;" shared/src/Shared.cjs || fail "$1: the other project keeps the text before the edit"
}
builds() { grep -c 'Finished .*compilation' "$log" || true; }
# The watcher writes the record before it says that it has finished.
edit_and_wait() {
  local before
  before=$(builds)
  edit
  watched_has_it "$1"
  wait_for_pattern_count "$log" 'Finished .*compilation' "$((before + 1))" 30 || fail "$1: the watcher did not finish"
}

edit
build_other 'Before the watcher'
"$REWATCH_EXECUTABLE" build > "$work/out" 2>&1 || { cat "$work/out"; fail 'The first build'; }
"$REWATCH_EXECUTABLE" -vv watch > "$log" 2>&1 &
pid=$!
wait_for_pattern "$log" 'Finished .*compilation' 60 || fail 'No first build'

for round in 1 2 3; do
  edit_and_wait "Round $round"
  build_other "Round $round"
  other_has_it "Round $round"
  edit_and_wait "Round $round, after the other project"
  build_other "Round $round, again"
  other_has_it "Round $round, again"
  [[ -f shared/src/Shared.mjs ]] || fail "Round $round: the output of the watched project is gone"
done
success "An edit that the watcher compiled is compiled for the other project"

# At one time, at different moments of the watcher's build.
for delay in 0 0.02 0.05 0.1 0.2; do
  edit
  sleep "$delay"
  build_other "Side by side after $delay s"
  watched_has_it "Side by side after $delay s"
  build_other "Side by side after $delay s, once more"
  other_has_it "Side by side after $delay s"
  edit_and_wait "After side by side"
  build_other 'After side by side'
  other_has_it "After side by side ($delay s)"
done
kill "$pid"
wait "$pid" 2>/dev/null || true
pid=''
"$REWATCH_EXECUTABLE" build > "$work/out" 2>&1 || { cat "$work/out"; fail 'The last build'; }
watched_has_it 'After the watcher stopped'
success "Builds beside those of the watcher lose no edit"
