#!/usr/bin/env bash
# A source folder can be named in `rescript.json` before it is made. The watcher
# reports it, builds when it is there, and watches it from then on.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source "$here/../utils.sh"
case "$REWATCH_EXECUTABLE" in
  *rescript-ocaml.exe|*rescript-ocaml.js)
    echo 'The OCaml executable has its own watcher.'
    exit 0
    ;;
esac
bold "Test: A source folder that is named before it is made"

work=$(mktemp -d)
log="$work/watch.log"
pid=''
trap 'status=$?; if [[ $status != 0 ]]; then tail -n 60 "$log"; fi; if [[ -n $pid ]]; then kill "$pid" 2>/dev/null || true; wait "$pid" 2>/dev/null || true; fi; rm -r "$work"' EXIT
fail() {
  error "$1"
  exit 1
}
project="$work/project"
mkdir -p "$project/src"
cd "$project"
sources='{"dir":"src","subdirs":true}'
configure() {
  printf '{"name":"late","sources":[%s],"package-specs":{"module":"esmodule","in-source":true},"suffix":".mjs"}\n' "$sources" > rescript.json
}
configure
printf 'let value = 1\n' > src/Main.res
"$REWATCH_EXECUTABLE" -vv watch > "$log" 2>&1 &
pid=$!
wait_for_pattern "$log" 'Finished .*compilation' 60 || fail 'No first build'

round=0
for folder in late one/two/deep; do
  round=$((round + 1))
  sources="$sources,{\"dir\":\"$folder\",\"subdirs\":true}"
  configure
  wait_for_pattern_count "$log" 'Could not read source folder' "$round" 30 || fail "$folder: not reported as missing"
  mkdir -p "$folder"
  printf 'let value = 1\n' > "$folder/First$round.res"
  wait_for_file "$folder/First$round.mjs" 30 || fail "$folder: not built when it was made"
  printf 'let value = 2\n' > "$folder/Second$round.res"
  wait_for_file "$folder/Second$round.mjs" 30 || fail "$folder: a later file was not built"
  mkdir "$folder/sub"
  printf 'let value = 3\n' > "$folder/sub/Third$round.res"
  wait_for_file "$folder/sub/Third$round.mjs" 30 || fail "$folder: a file in a new folder was not built"
  success "$folder: built when it was made, and watched"
done
