#!/usr/bin/env bash
# GenType and the new type checker (compiler-rust/docs/CHECKER_REWRITE.md, 10.24): a module
# is compiled from what the new checker made of it as long as no annotated module reaches
# it. One it reaches is compiled again, so that its declarations are there: the old checker
# compiles the annotated one, the new checker the others (decision 177).
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source "$here/../utils.sh"
case "$REWATCH_EXECUTABLE" in
  *rescript-ocaml.exe|*rescript-ocaml.js)
    echo 'The OCaml executable has one type checker.'
    exit 0
    ;;
esac
bold "Test: GenType reaches modules the new type checker compiled"

work=$(mktemp -d)
log="$work/watch.log"
pid=''
trap 'status=$?; if [[ $status != 0 ]]; then grep -v DEBUG "$log" | tail -n 60; fi; if [[ -n $pid ]]; then kill "$pid" 2>/dev/null || true; wait "$pid" 2>/dev/null || true; fi; rm -r "$work"' EXIT

mkdir -p "$work/project/src"
cd "$work/project"
cat > rescript.json <<'JSON'
{"name":"gentype-road","sources":"src","gentypeconfig":{},"package-specs":{"module":"esmodule","in-source":true},"suffix":".mjs"}
JSON
printf '{"name":"gentype-road","version":"0.0.0"}\n' > package.json
printf "type t<'a> = {value: 'a}\n" > src/Base.res
printf "type t<'b> = Base.t<'b>\n" > src/Alias.res
printf 'type t = string\n' > src/Unused.res
printf 'let id = (x: Alias.t<int>) => x\n' > src/Output.res
# What an earlier build left.
printf 'stale\n' > src/Output.gen.tsx
printf 'stale\n' > src/Unused.gen.tsx

export RESCRIPT_CHECKER=new
"$REWATCH_EXECUTABLE" watch -vv > "$log" 2>&1 &
pid=$!

# After an edit: the checker of each module named, and the output of a clean build by the
# old checker. `road` is `compiled` (new) or `kept`, with GenType as the reason.
state() {
  local road=$1 module line
  shift
  wait_for_pattern_count "$log" 'Finished .*compilation' "$builds" 60
  for module in "$@"; do
    line=$(grep -E "tc-(compiled|kept) .*src/$module\.res(:|\$)" "$log" | tail -n 1)
    echo "$line" | grep -oE "tc-.*"
    case "$road" in
      compiled) grep -q 'tc-compiled' <<< "$line" ;;
      kept) grep -q 'tc-kept .*: GenType$' <<< "$line" ;;
    esac
  done
  clean="$work/clean-$builds"
  mkdir -p "$clean/src"
  cp rescript.json package.json "$clean/"
  cp src/*.res "$clean/src/"
  RESCRIPT_CHECKER=old "$REWATCH_EXECUTABLE" build "$clean" > "$work/clean.log" 2>&1
  diff -r "$clean/src" src
}

edit() {
  builds=$(($(grep -c 'Finished .*compilation' "$log") + 1))
  printf '%s\n' "$2" > "$1.next"
  mv "$1.next" "$1"
}

builds=1
state compiled Base Alias Unused Output
[[ ! -e src/Output.gen.tsx && ! -e src/Unused.gen.tsx ]]
success "Without an annotation every module is compiled by the new checker"

edit src/Output.res '@genType let id = (x: Alias.t<int>) => x'
state kept Output
state compiled Base Alias
grep -q "from './Alias.gen'" src/Output.gen.tsx
state compiled Unused
success "An annotation has the modules it reaches compiled with their declarations"

edit src/Output.res 'let id = (x: Alias.t<int>) => x'
state compiled Output
[[ ! -e src/Output.gen.tsx ]]
edit src/Alias.res "type t<'c> = Base.t<'c>"
state compiled Alias
success "Without it the new checker compiles them again"

exit_watcher
wait "$pid"
pid=''
