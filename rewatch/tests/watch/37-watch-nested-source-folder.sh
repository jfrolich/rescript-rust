#!/usr/bin/env bash
# A source folder that is not directly in its package, such as `a/b/src`, is
# built again when it, or a folder above it, was away and is back, and is
# watched as before.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source "$here/../utils.sh"
case "$REWATCH_EXECUTABLE" in
  *rescript-ocaml.exe|*rescript-ocaml.js)
    echo 'The OCaml executable has its own watcher.'
    exit 0
    ;;
esac
bold "Test: A source folder two levels down goes away and comes back"

work=$(mktemp -d)
log="$work/watch.log"
pid=''
trap 'status=$?; if [[ $status != 0 ]]; then tail -n 60 "$log"; fi; if [[ -n $pid ]]; then kill "$pid" 2>/dev/null || true; wait "$pid" 2>/dev/null || true; fi; rm -r "$work"' EXIT

project="$work/project"
mkdir -p "$project/a/b/src"
cd "$project"
printf '{"name":"nested","sources":[{"dir":"a/b/src","subdirs":true}],"package-specs":{"module":"esmodule","in-source":false},"suffix":".mjs"}\n' > rescript.json
printf 'let value = 0\n' > a/b/src/Main.res

out=lib/es6/a/b/src
builds() { grep -c 'Finished .*compilation' "$log" || true; }
errors() { grep -c 'Could not read source folder' "$log" || true; }
fail() {
  error "$1"
  exit 1
}
# away COMMAND...: the source folder is gone after the command.
away() {
  local before
  before=$(errors)
  "$@"
  wait_for_pattern_count "$log" 'Could not read source folder' "$((before + 1))" 30 || fail "No error after: $*"
}
round=0
# back WHAT: the source folder is there again. It is built, an edit in it is,
# and a folder that is made in it.
back() {
  round=$((round + 1))
  wait_for_pattern_count "$log" 'Finished .*compilation' "$((finished + 1))" 30 || fail "$1: not built after it was back"
  printf 'let value = %s\n' "$round" > a/b/src/Main.res
  wait_for_pattern "$out/Main.mjs" "value = $round;" 30 || fail "$1: an edit was not built"
  mkdir "a/b/src/new$round"
  printf 'let value = 1\n' > "a/b/src/new$round/New$round.res"
  wait_for_file "$out/new$round/New$round.mjs" 30 || fail "$1: a new folder was not built"
  success "$1: built, and watched as before"
}

"$REWATCH_EXECUTABLE" -vv watch > "$log" 2>&1 &
pid=$!
wait_for_pattern "$log" 'Finished .*compilation' 60 || fail 'No first build'

away mv a/b/src "$work/src"
finished=$(builds)
mv "$work/src" a/b/src
back 'Moved away and back'

away rm -r a/b/src
finished=$(builds)
mkdir a/b/src
printf 'let value = 100\n' > a/b/src/Main.res
back 'Deleted and written again'

away mv a/b "$work/b"
finished=$(builds)
mkdir a/b
mv "$work/b/src" a/b/src
back 'The folder above moved away and made again'

# A file above the source folder is no source, and starts no build.
finished=$(builds)
printf 'let value = 1\n' > a/b/Stray.res
mkdir a/b/after
wait_for_pattern "$log" 'folder event .*/a/b/after"' 30 || fail 'No event of a folder next to the source folder'
printf 'let value = 200\n' > a/b/src/Main.res
wait_for_pattern "$out/Main.mjs" 'value = 200;' 30 || fail 'An edit after a file above the source folder was not built'
wait_for_pattern_count "$log" 'Finished .*compilation' "$((finished + 1))" 30 || fail 'No build finished'
[[ $(builds) -eq $((finished + 1)) ]] || fail 'A file above the source folder was built'
success "A file above the source folder causes no build"

exit_watcher
wait "$pid"
pid=''
