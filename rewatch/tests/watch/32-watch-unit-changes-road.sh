#!/usr/bin/env bash
# A module that the new type checker compiles, then the old one, then the new one again
# (compiler-rust/docs/CHECKER_REWRITE.md, 10.24): after every edit the watcher has the
# output of a clean build, and the next edit that changes nothing recompiles no reader.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source "$here/../utils.sh"
case "$REWATCH_EXECUTABLE" in
  *rescript-ocaml.exe|*rescript-ocaml.js)
    echo 'The OCaml executable has one type checker.'
    exit 0
    ;;
esac
bold "Test: a module that changes type checker between two edits"

work=$(mktemp -d)
log="$work/watch.log"
pid=''
trap 'status=$?; if [[ $status != 0 ]]; then grep -v DEBUG "$log" | tail -n 60; fi; if [[ -n $pid ]]; then kill "$pid" 2>/dev/null || true; wait "$pid" 2>/dev/null || true; fi; rm -r "$work"' EXIT

mkdir -p "$work/project/src"
cd "$work/project"
cat > rescript.json <<'JSON'
{"name":"changes-road","sources":"src","package-specs":{"module":"esmodule","in-source":true},"suffix":".mjs"}
JSON
# A type with a parameter: the two checkers store it differently in an interface.
interface="type t<'a> = {x: 'a}
let v: t<int>"
implementation="type t<'a> = {x: 'a}
let v = {x: 1}"
extensible="
type e = .."
printf '%s\n' "$interface" > src/Base.resi
printf '%s\n' "$implementation" > src/Base.res
printf 'let r = Base.v.x\n' > src/Reader.res
printf 'let s = Reader.r\n' > src/Second.res
printf 'let f = x => x\n' > src/Plain.res
printf 'let p = Plain.f(1)\n' > src/PlainReader.res

export RESCRIPT_CHECKER=new
"$REWATCH_EXECUTABLE" watch -vv > "$log" 2>&1 &
pid=$!
wait_for_pattern_count "$log" 'Finished .*compilation' 1 60

# The checker that compiled the file last.
road() {
  grep -E "tc-(compiled|declined|left|refused|checked|failed) .*$1( |\$)" "$log" | tail -n 1 | grep -oE 'tc-[a-z]+'
}

# After an edit: the checker of the file, how many modules were compiled, and the output
# of a clean build, by either checker.
state() {
  local file=$1 expected_road=$2 expected=$3 checker compiled
  wait_for_pattern_count "$log" 'Finished .*compilation' "$builds" 60
  compiled=$(grep '^Compiled' "$log" | tail -n 1)
  echo "$file: $(road "$file"), $compiled"
  # The shell of macOS does not stop at a `[[ .. ]]` that is false.
  [[ $(road "$file") == "$expected_road" ]] || return 1
  [[ -z $expected || $compiled == "Compiled $expected" ]] || return 1
  for checker in new old; do
    clean="$work/clean-$builds-$checker"
    mkdir -p "$clean/src"
    cp rescript.json "$clean/"
    cp src/*.res src/*.resi "$clean/src/"
    RESCRIPT_CHECKER=$checker "$REWATCH_EXECUTABLE" build "$clean" > "$work/clean.log" 2>&1
    diff -r "$clean/src" src
  done
}

edit() {
  builds=$(($(grep -c 'Finished .*compilation' "$log") + 1))
  printf '%s\n' "$2" > "$1.next"
  mv "$1.next" "$1"
}

builds=1
state Base.resi tc-compiled '5 modules'
state Plain.res tc-compiled '5 modules'

# The interface gets an extensible type, which the new checker leaves to the old one, and
# loses it again.
edit src/Base.res "$implementation$extensible"
state Base.resi tc-compiled '1 module'
# What Reader reads is the same, but the other checker stores it differently: Reader is
# compiled once more, and Second, which reads Reader, is not.
edit src/Base.resi "$interface$extensible"
state Base.resi tc-declined '2 modules'
edit src/Base.resi "$interface$extensible
// the same"
state Base.resi tc-declined '1 module'
edit src/Base.resi "$interface"
state Base.resi tc-compiled '2 modules'
edit src/Base.resi "$interface
// the same"
state Base.resi tc-compiled '1 module'
success "An interface that changes checker gives the output of a clean build"

# Only the implementation changes: its interface stays, so no reader is compiled. A value
# the interface hides is a warning, which the old checker reports; shown, it is an export.
edit src/Base.res "type t<'a> = {x: 'a}
let v = {x: 2}"
state Base.res tc-compiled '1 module'
edit src/Base.res "$implementation
let w = 2"
state Base.res tc-checked '1 module'
# Only the interface changes, and the implementation is compiled again for its exports.
edit src/Base.resi "$interface
let w: int"
state Base.res tc-compiled ''
success "One of an implementation and its interface changes, and the output is a clean build's"

# The implementation gets a warning, which the old checker reports, and loses it again.
edit src/Plain.res 'let f = x => {
  let unused = 1
  x
}'
state Plain.res tc-checked '1 module'
edit src/Plain.res 'let f = x => x'
state Plain.res tc-compiled '1 module'
success "An implementation that changes checker recompiles no reader"

exit_watcher
wait "$pid"
pid=''
