#!/usr/bin/env bash
# A build holds an open file for the lock of every package. macOS allows a
# process 256 open files unless it asks for more.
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
  echo 'Windows has no such limit.'
  exit 0
fi
bold "Test: More packages than files a process may open"

root=$(cd "$(mktemp -d)" && pwd -P)
trap 'rm -r "$root"' EXIT
count=400
mkdir -p "$root/src" "$root/node_modules"
list=''
for i in $(seq 1 $count); do
  mkdir -p "$root/packages/p$i/src"
  printf '{"name":"p%s","sources":"src"}\n' "$i" > "$root/packages/p$i/rescript.json"
  printf 'let value = %s\n' "$i" > "$root/packages/p$i/src/P$i.res"
  ln -s "../packages/p$i" "$root/node_modules/p$i"
  list="$list${list:+,}\"p$i\""
done
printf '{"name":"many","sources":"src","dependencies":[%s],"package-specs":{"module":"esmodule","in-source":true},"suffix":".mjs"}\n' \
  "$list" > "$root/rescript.json"
printf 'let value = P%s.value\n' "$count" > "$root/src/Main.res"
cd "$root"

status=0
(ulimit -S -n 256; "$REWATCH_EXECUTABLE" build > out.log 2>&1) || status=$?
[ "$status" = 0 ] || { tail -n 20 out.log; error 'A build does not ask for more open files'; exit 1; }
[ -f src/Main.mjs ] || { tail -n 20 out.log; error 'The build wrote nothing'; exit 1; }
success "A build asks for as many open files as it has packages"

(ulimit -n 256; "$REWATCH_EXECUTABLE" build > out.log 2>&1) || status=$?
[ "$status" != 0 ] || { tail -n 20 out.log; error 'A build went on without a lock for each package'; exit 1; }
grep -q 'limit of open files, 256' out.log || { tail -n 20 out.log; error 'The error does not name the limit'; exit 1; }
success "Without them it stops and names the limit"
