#!/usr/bin/env bash
# Two projects use the same packages: a build of one waits while the other
# builds them, and then compiles only what is new for it.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source "$here/../utils.sh"
case "$REWATCH_EXECUTABLE" in
  *rescript-ocaml.exe|*rescript-ocaml.js)
    echo 'The lock files are those of the Rust executable.'
    exit 0
    ;;
esac
bold "Test: Builds of projects that share packages take turns"

root=$(cd "$(mktemp -d)" && pwd -P)
first=
finish() {
  touch "$root/go"
  [ -z "$first" ] || kill "$first" 2> /dev/null || true
  [ -z "$first" ] || wait "$first" 2> /dev/null || true
  chmod -R u+w "$root"
  rm -r "$root"
}
trap finish EXIT
cd "$root"
# A file compiled in package p holds its build until `go` is there, once.
cat > hook.sh <<'HOOK'
if [ -e ../hold ] && mkdir ../held 2> /dev/null; then
  i=0
  while [ ! -e ../go ] && [ "$i" -lt 300 ]; do i=$((i + 1)); sleep 0.1; done
fi
HOOK
mkdir -p p/src q/src
printf '{"name":"p","sources":"src","js-post-build":{"cmd":"sh ../hook.sh"}}\n' > p/rescript.json
printf '{"name":"q","sources":"src"}\n' > q/rescript.json
for i in $(seq 1 20); do printf 'let value = %s\n' "$i" > "p/src/P$i.res"; done
printf 'let value = 0\n' > q/src/Q.res
save() { printf 'let x = "%s"\n' "$1" > p/src/X.res; }
save one
# project NAME SUFFIX PACKAGE PACKAGE
project() {
  mkdir -p "$1/src" "$1/node_modules"
  ln -s ../../p "$1/node_modules/p"
  ln -s ../../q "$1/node_modules/q"
  printf '{"name":"%s","sources":"src","dependencies":["%s","%s"],"package-specs":{"module":"esmodule","in-source":true},"suffix":"%s"}\n' \
    "$1" "$3" "$4" "$2" > "$1/rescript.json"
  printf 'Console.log2(X.x, Q.value)\n' > "$1/src/Main.res"
}
project a .a.mjs p q
project b .b.mjs q p
run() { "$REWATCH_EXECUTABLE" "$@"; }
build() { run build "$1" > "$1.log" 2>&1 || { cat "$1.log"; error "$2: the build of $1 failed"; exit 1; }; }
compiled() { sed -n 's/^.*Compiled \([0-9]*\) module.*$/\1/p' "$1.log"; }
is_held() { [ -d held ]; }
# Save X.res as $1 and hold the build of a that compiles it.
hold_a() {
  rm -f go
  [ ! -d held ] || rmdir held
  touch hold
  save "$1"
  run build a > a.log 2>&1 &
  first=$!
  poll 30 is_held || { cat a.log; error 'The build of a did not reach its js-post-build'; exit 1; }
  rm hold
}
waits() {
  wait_for_pattern "$1" "Waiting for the build of package 'p' by another project" 10 \
    || { cat "$1"; error "$2 did not wait for the build of a"; exit 1; }
}
let_a_finish() {
  touch go
  wait "$first" || { cat a.log; error 'The build of a failed'; exit 1; }
  first=
}

build a 'At first'
build b 'At first'

hold_a two
save three
run build b > b.log 2>&1 &
second=$!
waits b.log 'A build of b'
let_a_finish
wait "$second" || { cat b.log; error 'The build of b failed'; exit 1; }
grep -q three p/src/X.b.mjs || { cat b.log; error 'b left JavaScript older than the source'; exit 1; }
[ "$(compiled b)" -le 2 ] || { cat b.log; error 'b compiled more than the edit and what imports it'; exit 1; }
build a 'After b'
grep -q three p/src/X.a.mjs || { cat a.log; error 'a left JavaScript older than the source'; exit 1; }
[ "$(compiled a)" -le 2 ] || { cat a.log; error 'a compiled more than the edit and what imports it'; exit 1; }
for name in a b; do
  build "$name" 'Again'
  [ "$(compiled "$name")" = 0 ] || { cat "$name.log"; error "$name compiles without an edit"; exit 1; }
done
success "A build waits for a package another project builds"

# What changes in the configuration during the wait counts too.
hold_a three-again
run build b > b.log 2>&1 &
second=$!
waits b.log 'A build of b'
cp b/rescript.json b.json
sed 's/\.b\.mjs/.changed.mjs/' b.json > b/rescript.json
let_a_finish
wait "$second" || { cat b.log; error 'The build of b failed'; exit 1; }
[ -f p/src/X.changed.mjs ] || { cat b.log; error 'b used the configuration from before it waited'; exit 1; }
cp b.json b/rescript.json
build b 'With its own suffix'
success "A build that waited reads the configurations again"

# A check writes nothing and waits for nobody; a clean waits.
hold_a four
run build --check-only b > check.log 2>&1 || { cat check.log; error 'The check of b failed'; exit 1; }
! grep -q Waiting check.log || { cat check.log; error 'A check waited for a build'; exit 1; }
run clean b > clean.log 2>&1 &
second=$!
waits clean.log 'A clean of b'
let_a_finish
wait "$second" || { cat clean.log; error 'The clean of b failed'; exit 1; }
success "A clean waits too, a check does not"

# The lock ends with its process, however that ends.
build b 'After the clean'
hold_a five
run build b > b.log 2>&1 &
second=$!
waits b.log 'A build of b'
kill -9 "$first"
wait "$first" 2> /dev/null || true
first=
wait "$second" || { cat b.log; error 'The build of b failed after a was killed'; exit 1; }
touch go
build a 'After it was killed'
grep -q five p/src/X.a.mjs || { cat a.log; error 'a kept the JavaScript of the killed build'; exit 1; }
success "A killed build leaves no lock"

# A package that cannot be written, with nothing to compile in it.
build b 'Before the folder is read-only'
rm -f q/lib/rescript/.package.lock.guard
chmod -R a-w q
build b 'A read-only package'
chmod -R u+w q
success "A package that cannot be written does not stop a build"
