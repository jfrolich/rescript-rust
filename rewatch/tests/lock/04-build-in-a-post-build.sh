#!/usr/bin/env bash
# A js-post-build command that starts a build: refused at once when a build that
# waits for the command holds what it needs, and otherwise a build like others.
# Every command starts one build in the whole test, or the packages the builds
# share would start builds without end.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source "$here/../utils.sh"
case "$REWATCH_EXECUTABLE" in
  *rescript-ocaml.exe|*rescript-ocaml.js)
    echo 'The lock files are those of the Rust executable.'
    exit 0
    ;;
esac
bold "Test: A js-post-build command that starts a build"

root=$(cd "$(mktemp -d)" && pwd -P)
trap 'rm -r "$root"' EXIT
cd "$root"
export REWATCH_EXECUTABLE TEST_ROOT="$root"
# hook.sh NAME PROJECT: build PROJECT, once for each NAME, and end like that build
# every time: a build that fails compiles once more, with source locations.
cat > hook.sh <<'HOOK'
started="$TEST_ROOT/started.$1"
if mkdir "$started" 2> /dev/null; then
  status=0
  "$REWATCH_EXECUTABLE" build "$TEST_ROOT/$2" > "$TEST_ROOT/inner.$1.log" 2>&1 || status=$?
  echo "$status" > "$started/status"
fi
exit "$(cat "$started/status" 2> /dev/null || echo 0)"
HOOK
# project NAME COMMAND-ARGUMENTS DEPENDENCY...
project() {
  local name=$1 command=$2 dependency list=''
  shift 2
  mkdir -p "$name/src" "$name/node_modules"
  for dependency in "$@"; do
    ln -s "$root/$dependency" "$name/node_modules/$dependency"
    list="$list${list:+,}\"$dependency\""
  done
  [ -z "$command" ] || command=",\"js-post-build\":{\"cmd\":\"sh $root/hook.sh $command\"}"
  printf '{"name":"%s","sources":"src","dependencies":[%s],"package-specs":{"module":"esmodule","in-source":true},"suffix":".mjs"%s}\n' \
    "$name" "$list" "$command" > "$name/rescript.json"
  printf 'let value = 1\n' > "$name/src/M_$name.res"
}
# refused PROJECT NAME WHAT: the build of PROJECT fails because its command NAME does.
refused() {
  local status=0 before=$SECONDS
  "$REWATCH_EXECUTABLE" build "$1" > out.log 2>&1 || status=$?
  [ -d "started.$2" ] || { cat out.log; error "$1: the command did not run"; exit 1; }
  [ "$status" != 0 ] || { cat out.log; error "$1: a failed command does not fail the build"; exit 1; }
  grep -q "is building $3 and waits for its js-post-build command" "inner.$2.log" \
    || { cat out.log "inner.$2.log"; error "$1: the build in the command was not refused for $3"; exit 1; }
  [ $((SECONDS - before)) -lt 30 ] || { error "$1: the refusal came after a wait"; exit 1; }
}

project shared ''
project other '' shared
project same 'same same'
refused same same 'this project'
project first 'first other' shared
refused first first "package 'shared'"
success "A build that would wait for itself is refused"

# The holder is not the build that started this one, but the one before that.
project middle 'middle other'
project outer 'outer middle' shared
refused outer middle "package 'shared'"
success "Also for a build further up"

project alone ''
project last 'last alone' shared
"$REWATCH_EXECUTABLE" build last > out.log 2>&1 || { cat out.log inner.last.log; error 'A command that builds something else fails'; exit 1; }
[ -f alone/src/M_alone.mjs ] || { cat inner.last.log; error 'The build in the command wrote nothing'; exit 1; }
success "A command can build something else"

# A command that runs after the build can build the same project.
rm -r started.*
project after '' shared
"$REWATCH_EXECUTABLE" build after --after-build "sh $root/hook.sh after after" > out.log 2>&1 \
  || { cat out.log inner.after.log; error 'An --after-build command cannot build the project'; exit 1; }
[ -d started.after ] || { cat out.log; error 'The --after-build command did not run'; exit 1; }
success "An --after-build command can build the same project"
