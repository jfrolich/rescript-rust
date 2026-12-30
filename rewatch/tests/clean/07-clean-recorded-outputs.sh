#!/usr/bin/env bash
# A clean removes the record, so it also removes the generated JavaScript of an
# earlier suffix, which only the record names. What somebody may have written or
# kept on purpose stays: the JavaScript of a source that is gone, and a file that
# is not a generated one. So do the files of another project.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source "$here/../utils.sh"
case "$REWATCH_EXECUTABLE" in
  *rescript-ocaml.exe|*rescript-ocaml.js)
    echo 'The build record is that of the Rust executable.'
    exit 0
    ;;
esac
bold "Test: Clean removes the generated files of an earlier suffix"

root=$(mktemp -d)
trap 'rm -r "$root"' EXIT
fail() {
  cat "$root/out"
  error "$1"
  exit 1
}
src="$root/shared/src"
mkdir -p "$src"
printf '{"name":"shared","sources":"src"}\n' > "$root/shared/rescript.json"
printf 'let kept = 1\n' > "$src/Kept.res"
printf 'let written = 1\n' > "$src/Written.res"
printf '%%%%raw(`"use client"`)\nlet raw = 1\n' > "$src/Raw.res"
printf 'let gone = 1\n' > "$src/Gone.res"
printf 'let replaced = 1\n' > "$src/Replaced.res"
# configure PROJECT SUFFIX
configure() {
  printf '{"name":"%s","sources":"src","dependencies":["shared"],"package-specs":{"module":"esmodule","in-source":true},"suffix":"%s"}\n' \
    "$1" "$2" > "$root/$1/rescript.json"
}
for project in first second; do
  mkdir -p "$root/$project/src" "$root/$project/node_modules"
  ln -s ../../shared "$root/$project/node_modules/shared"
  printf 'let main = Kept.kept\n' > "$root/$project/src/Main.res"
done
configure first .mjs
configure second .cjs
run() {
  (cd "$root/$1" && "$REWATCH_EXECUTABLE" "$2" > "$root/out" 2>&1) || fail "$2 of $1 fails"
}

run second build
run first build
[[ -e "$src/Kept.mjs" && -e "$src/Gone.mjs" && -e "$src/Kept.cjs" ]] || fail 'The projects were not built'

# Two sources are gone: the generated file of one is kept, that of the other is
# written by hand now. No build knows of the third file.
rm "$src/Gone.res" "$src/Replaced.res"
printf 'export let replaced = 2;\n' > "$src/Replaced.mjs"
printf 'export let mine = 1;\n' > "$src/Mine.mjs"
run first clean
[[ -e "$src/Gone.mjs" ]] || fail 'The kept JavaScript of a source that is gone is removed'
grep -q 'replaced = 2' "$src/Replaced.mjs" || fail 'JavaScript written in the place of a source is removed'
[[ -e "$src/Mine.mjs" ]] || fail 'A file no build wrote is removed'
success "JavaScript without a source stays"

run first build
printf 'export let written = 2;\n' > "$src/Written.mjs"
configure first .js
run first clean
[[ ! -e "$src/Kept.mjs" && ! -e "$src/Raw.mjs" ]] || fail 'JavaScript of the earlier suffix is still there'
[[ ! -e "$root/first/src/Main.mjs" ]] || fail 'JavaScript of the project itself is still there'
grep -q 'written = 2' "$src/Written.mjs" || fail 'A file that is not generated is removed'
[[ -e "$src/Gone.mjs" && -e "$src/Replaced.mjs" && -e "$src/Mine.mjs" ]] || fail 'JavaScript without a source is removed'
[[ -e "$src/Kept.cjs" ]] || fail 'JavaScript of the other project is removed'
run first build
[[ -e "$src/Kept.js" && ! -e "$src/Kept.mjs" ]] || fail 'The build after the clean is wrong'
success "Generated files of an earlier suffix are removed"
