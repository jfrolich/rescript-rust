#!/usr/bin/env bash
# A watcher that cannot take a lock says so once, keeps the edit, and builds it
# as soon as it can, without another event.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source "$here/../utils.sh"
case "$REWATCH_EXECUTABLE" in
  *rescript-ocaml.exe|*rescript-ocaml.js)
    echo 'The lock files are those of the Rust executable.'
    exit 0
    ;;
esac
if is_windows || [ "$(id -u)" = 0 ]; then
  echo 'This user can write in a read-only folder.'
  exit 0
fi
bold "Test: A watcher that cannot take a lock"

root=$(cd "$(mktemp -d)" && pwd -P)
pid=
finish() {
  chmod u+w "$root/lib/rescript" 2> /dev/null || true
  [ -z "$pid" ] || kill "$pid" 2> /dev/null || true
  [ -z "$pid" ] || wait "$pid" 2> /dev/null || true
  rm -r "$root"
}
trap finish EXIT
cd "$root"
mkdir src
printf '{"name":"no-lock","sources":"src","package-specs":{"module":"esmodule","in-source":true},"suffix":".mjs"}\n' > rescript.json
save() { printf 'let x = "%s"\n' "$1" > src/Main.res; }
save before
"$REWATCH_EXECUTABLE" watch > watch.log 2>&1 &
pid=$!
wait_for_pattern watch.log 'Finished' 30 || { cat watch.log; error 'The watcher did not build'; exit 1; }
# The lock file goes when the build is recorded, after it is reported.
wait_for_file_gone lib/rescript/build.lock 30 || { error 'The build lock is still held'; exit 1; }

chmod a-w lib/rescript
save after
wait_for_pattern watch.log 'Could not start ReScript build' 30 || { cat watch.log; error 'The watcher does not say that it has no lock'; exit 1; }
# It tries again about twenty times.
sleep 1
[ "$(grep -c 'Could not start ReScript build' watch.log)" = 1 ] || { tail -n 5 watch.log; error 'The watcher repeats the error'; exit 1; }
! grep -q after src/Main.mjs || { error 'The watcher built without its lock'; exit 1; }
chmod u+w lib/rescript
wait_for_pattern src/Main.mjs after 30 || { cat watch.log; error 'The edit is lost'; exit 1; }
success "The watcher says so once and builds the edit later"
