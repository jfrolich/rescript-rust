#!/usr/bin/env bash
# A build waits until another build of the same project has finished, one of
# `rescript build` and one of a watcher.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source "$here/../utils.sh"
case "$REWATCH_EXECUTABLE" in
  *rescript-ocaml.exe|*rescript-ocaml.js)
    echo 'The lock files are those of the Rust executable.'
    exit 0
    ;;
esac
bold "Test: One build of a project at a time"

root=$(mktemp -d)
first=
finish() {
  touch "$root/go"
  [ -z "$first" ] || kill "$first" 2> /dev/null || true
  [ -z "$first" ] || wait "$first" 2> /dev/null || true
  rm -r "$root"
}
trap finish EXIT
mkdir -p "$root/src"
# The command of the first compiled file holds its build until `go` is there.
cat > "$root/hook.sh" <<'HOOK'
if [ -e hold ] && mkdir held 2> /dev/null; then
  i=0
  while [ ! -e go ] && [ "$i" -lt 300 ]; do i=$((i + 1)); sleep 0.1; done
fi
HOOK
printf '{"name":"one-build","sources":"src","package-specs":{"module":"esmodule","in-source":true},"suffix":".mjs","js-post-build":{"cmd":"sh hook.sh"}}\n' \
  > "$root/rescript.json"
cd "$root"
save() { printf 'let x = "%s"\n' "$1" > src/Main.res; }
hold() { rm -f go; [ ! -d held ] || rmdir held; touch hold; }
is_held() { [ -d held ]; }

# second_build_waits HOLDER: the build of HOLDER is held; one more has to wait.
second_build_waits() {
  poll 30 is_held || { cat "$root/first.log"; error "$1 did not reach its js-post-build"; exit 1; }
  rm hold
  save after
  "$REWATCH_EXECUTABLE" build > second.log 2>&1 &
  local second=$!
  if ! wait_for_pattern second.log 'Waiting for other build to finish' 10; then
    cat second.log
    error "A build did not wait for $1"
    exit 1
  fi
  touch go
  wait "$second" || { cat second.log; error "The build that waited for $1 failed"; exit 1; }
  grep -q after src/Main.mjs || { cat second.log; error "The JavaScript is older than the source after $1"; exit 1; }
  success "A build waits for $1"
}

save before
hold
"$REWATCH_EXECUTABLE" build > first.log 2>&1 &
first=$!
second_build_waits 'another build'
wait "$first" || { cat first.log; error 'The first build failed'; exit 1; }
first=

"$REWATCH_EXECUTABLE" watch > first.log 2>&1 &
first=$!
wait_for_pattern first.log 'Finished' 30 || { cat first.log; error 'The watcher did not build'; exit 1; }
# The first build is recorded after it is reported; a build takes the same lock.
"$REWATCH_EXECUTABLE" build > second.log 2>&1 || { cat second.log; error 'A build beside a watcher failed'; exit 1; }
hold
save during
second_build_waits 'the build of a watcher'
