#!/usr/bin/env bash
# A watcher builds after an event of a folder: one that is made with files in
# it, moved, renamed or deleted. Such an event names no source file.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source "$here/../utils.sh"
case "$REWATCH_EXECUTABLE" in
  *rescript-ocaml.exe|*rescript-ocaml.js)
    echo 'The OCaml executable has its own watcher.'
    exit 0
    ;;
esac
bold "Test: Folders that are made, moved, renamed or deleted are built"

work=$(mktemp -d)
log="$work/watch.log"
pid=''
trap 'status=$?; if [[ $status != 0 ]]; then tail -n 60 "$log"; fi; if [[ -n $pid ]]; then kill "$pid" 2>/dev/null || true; wait "$pid" 2>/dev/null || true; fi; rm -r "$work"' EXIT

project="$work/project"
mkdir -p "$project/src" "$project/flat" "$work/outside/moved/deep" "$work/outside/flat"
cd "$project"
# The outputs go to folders of their own, which the first build makes inside
# the recursive source folder `.` of the package `generated`.
mkdir -p generated/code node_modules
ln -s ../generated node_modules/generated
cat > rescript.json <<'JSON'
{"name":"folders","sources":[{"dir":"src","subdirs":true},"flat"],"dependencies":["generated"],"package-specs":{"module":"esmodule","in-source":false},"suffix":".mjs"}
JSON
printf '{"name":"generated","sources":{"dir":".","subdirs":true}}\n' > generated/rescript.json
printf 'let value = 1\n' > generated/code/Generated.res
printf 'let value = 0\n' > src/Main.res
printf 'let value = 0\n' > flat/Flat.res
printf 'let value = 1\n' > "$work/outside/moved/Moved.res"
printf 'let value = 1\n' > "$work/outside/moved/deep/Deep.res"
printf 'let value = 1\n' > "$work/outside/flat/Below.res"

out=lib/es6
builds() { grep -c 'Finished .*compilation' "$log" || true; }
fail() {
  error "$1"
  exit 1
}
output() { wait_for_file "$out/$1" 30 || fail "$2: $1 was not compiled"; }
gone() { wait_for_file_gone "$out/$1" 30 || fail "$2: $1 is still there"; }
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
main=0
# An edit of a file, built after everything before it. `$1` is how many builds
# there may be since the last call, that of this edit included.
settled() {
  main=$((main + 1))
  printf 'let value = %s\n' "$main" > src/Main.res
  wait_for_pattern "$out/src/Main.mjs" "value = $main;" 30 || fail "$2: the next edit was not built"
  wait_for_pattern_count "$log" 'Finished .*compilation' "$((counted + 1))" 30 || fail "$2: no build finished"
  local now
  now=$(builds)
  [[ $((now - counted)) -le $1 ]] || fail "$2: $((now - counted)) builds, at most $1 expected"
  counted=$now
}

"$REWATCH_EXECUTABLE" -vv watch > "$log" 2>&1 &
pid=$!
wait_for_pattern "$log" 'Finished .*compilation' 60 || fail 'No first build'
wait_for_file generated/lib/es6/code/Generated.mjs 30
counted=1
settled 1 'The folders of the first build'
success "The output folders of a build cause no other"

mv "$work/outside/moved" src/moved
output src/moved/Moved.mjs 'Moved in'
output src/moved/deep/Deep.mjs 'Moved in'
printf 'let value = 2\n' > src/moved/deep/Deep.res
wait_for_pattern "$out/src/moved/deep/Deep.mjs" 'value = 2;' 30 || fail 'Moved in: an edit after it was not built'
settled 3 'Moved in'
success "A folder moved in is built, and an edit in it after that"

mv src/moved src/renamed
output src/renamed/deep/Deep.mjs 'Renamed'
gone src/moved/Moved.mjs 'Renamed'
printf 'let value = 3\n' > src/renamed/deep/Deep.res
wait_for_pattern "$out/src/renamed/deep/Deep.mjs" 'value = 3;' 30 || fail 'Renamed: an edit after it was not built'
settled 3 'Renamed'
success "A renamed folder is built, and an edit in it after that"

# Made and filled at once, many times: on Linux the files can be there before
# the folder is watched.
for round in 1 2 3 4 5 6 7 8 9 10; do
  mkdir "src/once$round" && printf 'let value = 1\n' > "src/once$round/Once$round.res"
  mkdir -p "src/two$round/deep" && printf 'let value = 1\n' > "src/two$round/deep/Two$round.res"
  output "src/once$round/Once$round.mjs" 'Made and filled'
  output "src/two$round/deep/Two$round.mjs" 'Made and filled'
  printf 'let value = 2\n' > "src/two$round/deep/Two$round.res"
  wait_for_pattern "$out/src/two$round/deep/Two$round.mjs" 'value = 2;' 30 || fail 'Made and filled: an edit after it was not built'
done
success "A folder made and filled at once is built, also two levels deep"
counted=$(builds)
settled 4 'Made and filled'

after_event src/empty mkdir src/empty src/empty/deep
settled 1 'An empty folder'
after_event src/empty rmdir src/empty/deep src/empty
settled 1 'An empty folder removed'
success "An empty folder causes no build"

after_event flat/below mv "$work/outside/flat" flat/below
settled 1 'Below a folder that is not recursive'
printf 'let value = 2\n' > flat/below/Below.res
after_event flat/after mkdir flat/after
settled 1 'Below a folder that is not recursive'
[[ ! -e "$out/flat/below/Below.mjs" ]] || fail 'A folder below one that is not recursive was built'
success "A source folder that is not recursive watches no folders in it"

rm -r src/once1
gone src/once1/Once1.mjs 'Deleted'
settled 3 'Deleted'
success "The outputs of a deleted folder are removed"

# A module that others use goes with its folder.
printf 'let value = Moved.value\n' > src/User.res
output src/User.mjs 'A user'
settled 2 'A user'
mv src/renamed "$work/outside/away"
wait_for_pattern "$log" "Moved can't be found" 30 ||
  fail 'Moved out: the module that used it was accepted'
mv "$work/outside/away" src/back
output src/back/Moved.mjs 'Moved back'
success "A used module that is moved out is an error until it is back"

# The source folder itself.
finished=$(builds)
mv flat "$work/outside/flat"
wait_for_pattern "$log" 'Could not read source folder' 30 || fail 'A source folder that is gone was accepted'
mv "$work/outside/flat" flat
wait_for_pattern_count "$log" 'Finished .*compilation' "$((finished + 1))" 30 || fail 'No build after the source folder was back'
printf 'let value = 7\n' > flat/Flat.res
wait_for_pattern "$out/flat/Flat.mjs" 'value = 7;' 30 || fail 'The source folder that is back is not watched'
success "A source folder that is moved away and back is watched again"

# A source folder that the configuration names later, and one without files.
mkdir later none
printf 'let value = 1\n' > later/Later.res
finished=$(builds)
sed 's/"flat"/"flat","none",{"dir":"later","subdirs":true}/' rescript.json > "$work/rescript.json"
mv "$work/rescript.json" rescript.json
output later/Later.mjs 'Another source folder'
wait_for_pattern_count "$log" 'Finished .*compilation' "$((finished + 1))" 30 || fail 'Another source folder: no build finished'
mkdir "$work/outside/more"
printf 'let value = 1\n' > "$work/outside/more/More.res"
mv "$work/outside/more" later/more
output later/more/More.mjs 'Moved into another source folder'
success "A folder moved into a source folder that was added later is built"

rmdir none
wait_for_pattern "$log" 'Could not read source folder "none"' 30 || fail 'An empty source folder that is gone was accepted'
mkdir none
printf 'let value = 1\n' > none/None.res
output none/None.mjs 'The empty source folder is back'
success "An empty source folder that is deleted is an error until it is back"

exit_watcher
wait "$pid"
pid=''
