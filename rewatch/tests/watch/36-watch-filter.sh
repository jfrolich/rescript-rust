#!/usr/bin/env bash
# `watch --filter` builds after an edit of a file the filter keeps, and not
# after one of a file it leaves out. The filter is matched with the name of the
# file, by the watcher as by the scan.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source "$here/../utils.sh"
case "$REWATCH_EXECUTABLE" in
  *rescript-ocaml.exe|*rescript-ocaml.js)
    echo 'The OCaml executable has its own watcher.'
    exit 0
    ;;
esac
bold "Test: A watcher with a filter builds for the files the filter keeps"

work=$(mktemp -d)
log="$work/watch.log"
pid=''
trap 'status=$?; if [[ $status != 0 ]]; then tail -n 40 "$log"; fi; if [[ -n $pid ]]; then kill "$pid" 2>/dev/null || true; wait "$pid" 2>/dev/null || true; fi; rm -r "$work"' EXIT

builds() { grep -c 'Finished .*compilation' "$log" || true; }
fail() {
  error "$1"
  exit 1
}

# after_event FOLDER COMMAND...: run the command and wait until the watcher
# has taken the event of the folder. An edit made at once could be built
# together with it, which would hide a build of the event itself.
after_event() {
  local event="folder event .*/$1\"" before
  shift
  before=$(grep -c "$event" "$log" || true)
  "$@"
  wait_for_pattern_count "$log" "$event" "$((before + 1))" 30 || fail "No event after: $*"
}

# start FILTER: watch a project of files whose names and folders differ in what
# the filters below ask for.
start() {
  filter=$1
  project="$work/$2"
  mkdir -p "$project/src/deep"
  cd "$project"
  printf '{"name":"filter","sources":{"dir":"src","subdirs":true},"package-specs":{"module":"esmodule","in-source":true},"suffix":".mjs"}\n' > rescript.json
  for file in Kept deep/KeptToo Other deep/Other2 Deep; do printf 'let value = 0\n' > "src/$file.res"; done
  "$REWATCH_EXECUTABLE" -vv watch --filter "$filter" > "$log" 2>&1 &
  pid=$!
  wait_for_pattern "$log" 'Finished .*compilation' 60 || fail "$filter: no first build"
}
stop() {
  exit_watcher
  wait "$pid"
  pid=''
}
round=0
# kept FILE: an edit of it is built, by one build since the last call.
kept() {
  local before
  before=$(builds)
  round=$((round + 1))
  printf 'let value = %s\n' "$round" > "src/$1.res"
  wait_for_pattern "src/$1.mjs" "value = $round;" 20 || fail "$filter: an edit of $1.res was not built"
  wait_for_pattern_count "$log" 'Finished .*compilation' "$((${counted:-$before} + 1))" 20 || fail "$filter: no build finished"
  [[ $(builds) -eq $((${counted:-$before} + 1)) ]] || fail "$filter: more than one build for $1.res"
  counted=''
}
# left_out FILE: an edit of it starts no build. The next `kept` counts.
left_out() {
  counted=$(builds)
  printf 'let value = 100\n' > "src/$1.res"
  [[ ! -e "src/$1.mjs" ]] || fail "$filter: $1.res was compiled"
}

start '^Kept' anchored
kept Kept
kept deep/KeptToo
left_out Other
kept Kept
left_out deep/Other2
kept deep/KeptToo
# A folder that is made or moved is scanned with the filter too.
mkdir "$work/moved" "$work/moved2"
printf 'let value = 1\n' > "$work/moved/Other3.res"
counted=$(builds)
after_event src/moved mv "$work/moved" src/moved
kept Kept
printf 'let value = 1\n' > "$work/moved2/Kept3.res"
mv "$work/moved2" src/moved2
wait_for_file src/moved2/Kept3.mjs 20 || fail "$filter: a file it keeps was not built after its folder was moved in"
[[ ! -e src/moved/Other3.mjs ]] || fail "$filter: Other3.res was compiled"
stop
success "An expression with ^ is matched with the start of the file name"

start 'Too\.res$' end
kept deep/KeptToo
left_out Kept
kept deep/KeptToo
stop
success "An expression with \$ is matched with the end of the file name"

start '[dD]eep' folder
kept Deep
left_out deep/KeptToo
kept Deep
[[ ! -e src/deep/KeptToo.mjs ]] || fail 'A file was kept for the name of its folder'
stop
success "The name of a folder keeps no file"
