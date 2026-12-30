#!/usr/bin/env bash
# Builds behind one that holds a package for longer than the limit, which the
# test makes short. An ordinary build waits on; one inside a js-post-build
# command gives up, for two such commands could wait for each other for ever.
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
  echo 'The commands of this test need a shell.'
  exit 0
fi
bold "Test: Builds that wait for longer than the limit"

root=$(cd "$(mktemp -d)" && pwd -P)
pids=()
finish() {
  touch "$root/go"
  for pid in ${pids[@]+"${pids[@]}"} $(cat "$root"/inner.*.pid 2> /dev/null); do
    kill "$pid" 2> /dev/null || true
  done
  for pid in ${pids[@]+"${pids[@]}"}; do wait "$pid" 2> /dev/null || true; done
  rm -r "$root"
}
trap finish EXIT
cd "$root"
export REWATCH_EXECUTABLE TEST_ROOT="$root" RESCRIPT_TEST_LOCK_LIMIT_SECONDS=2
# Each command acts once, by the folder it makes, and later ends like that time:
# a build that fails compiles once more. `inner` runs a build of PROJECT.
cat > hook.sh <<'HOOK'
kind=$1 name=$2 project=$3
started="$TEST_ROOT/started.$name"
inner() {
  "$@" "$REWATCH_EXECUTABLE" build "$TEST_ROOT/$project" > "$TEST_ROOT/inner.$name.log" 2>&1 &
  echo "$!" > "$TEST_ROOT/inner.$name.pid"
  wait "$!"
}
wait_for() {
  i=0
  while [ ! -e "$1" ] && [ "$i" -lt 300 ]; do i=$((i + 1)); sleep 0.1; done
}
[ ! -e "$TEST_ROOT/quiet" ] || exit 0
if mkdir "$started" 2> /dev/null; then
  status=0
  case $kind in
    hold) wait_for "$TEST_ROOT/go" ;;
    cross) wait_for "$TEST_ROOT/started.$4"; inner env || status=$? ;;
    emptied) inner env -u RESCRIPT_WAITING_BUILDS || status=$? ;;
  esac
  echo "$status" > "$started/status"
fi
exit "$(cat "$started/status" 2> /dev/null || echo 0)"
HOOK
# project NAME PACKAGE [COMMAND-ARGUMENTS]
project() {
  local command=''
  mkdir -p "$1/src" "$1/node_modules" "$2/src"
  printf '{"name":"%s","sources":"src"}\n' "$2" > "$2/rescript.json"
  [ -e "$2/src/Of_$2.res" ] || printf 'let value = "one"\n' > "$2/src/Of_$2.res"
  ln -s "$root/$2" "$1/node_modules/$2"
  [ -z "${3-}" ] || command=",\"js-post-build\":{\"cmd\":\"sh $root/hook.sh $3\"}"
  printf '{"name":"%s","sources":"src","dependencies":["%s"],"package-specs":{"module":"esmodule","in-source":true},"suffix":".%s.mjs"%s}\n' \
    "$1" "$2" "$1" "$command" > "$1/rescript.json"
  printf 'let value = Of_%s.value\n' "$2" > "$1/src/M_$1.res"
}
start() {
  "$REWATCH_EXECUTABLE" build "$1" > "$1.log" 2>&1 &
  pids+=("$!")
}
# build PROJECT PACKAGE: a build that must work and leave the text of the save.
build() {
  "$REWATCH_EXECUTABLE" build "$1" > "$1.log" 2>&1 || { cat "$1.log"; error "The build of $1 fails afterwards"; exit 1; }
  grep -q '"two"' "$2/src/Of_$2.$1.mjs" || { error "$1 has JavaScript from before the save"; exit 1; }
}

project works shared 'hold works -'
project waits shared
start works
first=${pids[0]}
poll 30 test -d started.works || { cat works.log; error 'The command did not run'; exit 1; }
start waits
second=${pids[1]}
wait_for_pattern waits.log "Still waiting for the build of package 'shared' by another project after 2 seconds (process ID $first)" 20 \
  || { cat waits.log; error 'A long wait is not reported'; exit 1; }
wait_for_pattern works.log 'is still running after 2 seconds' 20 \
  || { cat works.log; error 'A long js-post-build command is not reported'; exit 1; }
touch go
wait "$first" || { cat works.log; error 'The build that was waited for failed'; exit 1; }
wait "$second" || { cat waits.log; error 'The build gave up behind one that works'; exit 1; }
[ "$(grep -c 'Still waiting' waits.log)" = 1 ] || { cat waits.log; error 'The long wait is reported again'; exit 1; }
[ "$(grep -c 'is still running' works.log)" = 1 ] || { cat works.log; error 'The long command is reported again'; exit 1; }
[ -e shared/src/Of_shared.waits.mjs ] || { error 'The build that waited wrote nothing'; exit 1; }
success "An ordinary build waits for as long as the other one works"

# left builds x and its command one that needs y; right the other way round.
project left x 'cross left needs_y right'
project right y 'cross right needs_x left'
project needs_y y
project needs_x x
start left
start right
status=0
for index in 2 3; do
  poll 30 process_is_gone "${pids[$index]}" \
    || { cat left.log right.log inner.*.log; error 'Two commands that wait for each other do not end'; exit 1; }
  wait "${pids[$index]}" || status=1
done
[ "$status" = 1 ] || { cat left.log right.log; error 'Both builds worked: the commands did not cross'; exit 1; }
cat inner.left.log inner.right.log > inner.log
grep -q 'has been building package .* for 2 seconds. This build does not wait any longer' inner.log \
  || { cat inner.log; error 'The build in the command does not say why it gave up'; exit 1; }
touch quiet
for package in x y; do printf 'let value = "two"\n' > "$package/src/Of_$package.res"; done
build left x; build right y; build needs_y y; build needs_x x
success "Builds in two commands that wait for each other end"

# Without the environment that build cannot know, but the one outside says so.
rm quiet
project outer z 'emptied outer inner_z'
project inner_z z
start outer
outer=${pids[4]}
wait_for_pattern outer.log "is still running after 2 seconds.*process ID $outer" 20 \
  || { cat outer.log; error 'A command that waits for its own build is not reported'; exit 1; }
grep -q 'hook.sh emptied outer' outer.log || { cat outer.log; error 'The message does not name the command'; exit 1; }
kill "$outer"
wait "$outer" 2> /dev/null || true
wait_for_pattern inner.outer.log 'Finished compilation' 20 || { cat inner.outer.log; error 'The build inside does not go on'; exit 1; }
touch quiet
printf 'let value = "two"\n' > z/src/Of_z.res
build outer z; build inner_z z
success "A command that waits for its own build is reported"
