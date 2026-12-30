#!/usr/bin/env bash
# A build stands still after it read a source. The source is saved and the
# project built again: the first build must not have the last word.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source "$here/../utils.sh"
case "$REWATCH_EXECUTABLE" in
  *rescript-ocaml.exe|*rescript-ocaml.js)
    echo 'The lock files are those of the Rust executable.'
    exit 0
    ;;
esac
if is_windows; then
  echo 'Windows cannot stop a process and let it go on.'
  exit 0
fi
bold "Test: A build that stands still while the project is built again"

root=$(mktemp -d)
first=
finish() {
  [ -z "$first" ] || kill -9 "$first" 2> /dev/null || true
  [ -z "$first" ] || wait "$first" 2> /dev/null || true
  rm -r "$root"
}
trap finish EXIT
cd "$root"
mkdir src
printf '{"name":"stopped","sources":"src","package-specs":{"module":"esmodule","in-source":true},"suffix":".mjs"}\n' > rescript.json
# A chain, which compiles one after another, with X at its end.
count=400
body=$(for i in $(seq 60); do printf 'let f%s = (x: int) => switch x { | 0 => 1 | n => n * %s }\n' "$i" "$i"; done)
printf 'let v = 1\n%s\n' "$body" > src/M0.res
for i in $(seq $((count - 1))); do printf 'let v = M%s.v + 1\n%s\n' $((i - 1)) "$body" > "src/M$i.res"; done
save() { printf 'let x = "%s"\nlet a = M%s.v\n' "$1" $((count - 1)) > src/X.res; }

save before
"$REWATCH_EXECUTABLE" build > first.log 2>&1 &
first=$!
deadline=$((SECONDS + 30))
until [ -e src/M20.mjs ]; do
  [ "$SECONDS" -lt "$deadline" ] || { cat first.log; error 'The first build wrote nothing'; exit 1; }
done
kill -STOP "$first"
[ ! -e src/X.mjs ] || { error 'The first build was not stopped in time, so this shows nothing'; exit 1; }

save after
"$REWATCH_EXECUTABLE" build > second.log 2>&1 &
second=$!
# Whether it waits or not is asked below: the JavaScript counts first.
has_answered() { file_has_pattern second.log "Waiting for other build to finish... (process ID $first)" || process_is_gone "$second"; }
poll 30 has_answered || { cat second.log; error 'The second build neither waits nor ends'; exit 1; }
kill -CONT "$first"
wait "$first" || { cat first.log; error 'The first build failed'; exit 1; }
first=
wait "$second" || { cat second.log; error 'The second build failed'; exit 1; }
grep -q after src/X.mjs || { error 'The JavaScript is of the source from before the save'; exit 1; }
"$REWATCH_EXECUTABLE" build > third.log 2>&1
grep -q 'Compiled 0 modules' third.log || { cat third.log; error 'A build without an edit compiles'; exit 1; }
grep -q 'Waiting for other build' second.log || { cat second.log; error 'The second build did not wait'; exit 1; }
success "The second build waits and gives the JavaScript of the save"
