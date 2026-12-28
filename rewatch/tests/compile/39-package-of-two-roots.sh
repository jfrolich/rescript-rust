#!/usr/bin/env bash
# Two projects that compile one package to different files: a build of one
# leaves the files of the other, which still has to run.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source "$here/../utils.sh"
case "$REWATCH_EXECUTABLE" in
  *rescript-ocaml.exe|*rescript-ocaml.js)
    echo 'The build record is that of the Rust executable.'
    exit 0
    ;;
esac
bold "Test: Two projects that use one package leave each other's outputs"

root=$(mktemp -d)
trap 'rm -r "$root"' EXIT
mkdir -p "$root/shared/src"
printf '{"name":"shared","sources":"src"}\n' > "$root/shared/rescript.json"
printf 'let value = 1\n' > "$root/shared/src/Shared.res"
# project NAME MODULE SUFFIX
project() {
  mkdir -p "$root/$1/src" "$root/$1/node_modules"
  ln -s ../../shared "$root/$1/node_modules/shared"
  printf '{"name":"%s","sources":"src","dependencies":["shared"],"package-specs":{"module":"%s","in-source":true},"suffix":"%s"}\n' \
    "$1" "$2" "$3" > "$root/$1/rescript.json"
  printf 'Console.log(Shared.value)\n' > "$root/$1/src/Main.res"
}
project first esmodule .mjs
project second commonjs .cjs
build() {
  (cd "$root/$1" && "$REWATCH_EXECUTABLE" build > "$root/out" 2>&1) || { cat "$root/out"; exit 1; }
}
both_there() {
  for file in Shared.mjs Shared.cjs; do
    [[ -f "$root/shared/src/$file" ]] || { error "$1: $file is gone"; exit 1; }
  done
}

build first
build second
both_there 'The second project built'
build first
both_there 'The first project built again'
build second
grep -q 'Compiled 0 modules' "$root/out" || { cat "$root/out"; error 'Unchanged projects compile again'; exit 1; }
printf 'let value = 2\n' > "$root/shared/src/Other.res"
build first
both_there 'A source added'
success "The outputs for another project stay"

# The same project with another suffix takes its old outputs with it.
sed 's/\.mjs/.js/' "$root/first/rescript.json" > "$root/first/new.json"
mv "$root/first/new.json" "$root/first/rescript.json"
build first
[[ -f "$root/shared/src/Shared.js" ]] || { error 'The new suffix was not used'; exit 1; }
[[ ! -f "$root/shared/src/Shared.mjs" ]] || { error 'The output with the old suffix is still there'; exit 1; }
success "Another suffix replaces the outputs of its project"
