#!/bin/bash
set -eu
cd "$(dirname "$0")"
source ../utils.sh

bold "Test: another compiler or configuration does not go on from a failed first build"
work=$(mktemp -d)
trap 'rm -r "$work"' EXIT

write_project() {
  mkdir -p "$1/src"
  write_config "$1" ""
  printf 'let value = 1\n' > "$1/src/A.res"
  printf 'let value = A.value + 1\n' > "$1/src/B.res"
  printf 'let value: int = "one"\n' > "$1/src/Bad.res"
}
write_config() {
  printf '{"name":"failed-first-build","sources":"src","package-specs":{"module":"esmodule","in-source":true}%s}\n' \
    "$2" > "$1/rescript.json"
}
# A first build that stops at the type error in Bad.
expect_type_error() {
  timeout 10 "$REWATCH_EXECUTABLE" build "$1" > "$work/out" 2>&1 && exit 1
  grep -q "should be an instance of type\|has type" "$work/out" || { cat "$work/out"; exit 1; }
}
# The sources that a build repairs, and the build of that project from nothing.
expect_clean_build() {
  printf 'let value: int = 1\n' > "$1/src/Bad.res"
  cp -R "$1" "$1-clean"
  rm -r "$1-clean/lib"
  find "$1-clean/src" -type f ! -name '*.res' -exec rm {} +
  timeout 10 "$REWATCH_EXECUTABLE" build "$1-clean" > "$work/clean.out" 2>&1
  timeout 10 "$REWATCH_EXECUTABLE" build "$1" > "$work/out" 2>&1
  grep -qx 'Compiled 3 modules' "$work/out" || { cat "$work/out"; exit 1; }
  diff -ru "$1-clean/src" "$1/src"
}

# The printer is part of the compiler's hash.
write_project "$work/compiler"
RESCRIPT_JS_PRINTER=oxc expect_type_error "$work/compiler"
expect_clean_build "$work/compiler"

write_project "$work/configuration"
expect_type_error "$work/configuration"
write_config "$work/configuration" ',"sourceMap":{"enabled":"always","mode":"linked"}'
expect_clean_build "$work/configuration"

# The same compiler and configuration do go on from it.
write_project "$work/same"
expect_type_error "$work/same"
printf 'let value: int = 1\n' > "$work/same/src/Bad.res"
timeout 10 "$REWATCH_EXECUTABLE" build "$work/same" > "$work/out" 2>&1
grep -qx 'Compiled 1 module' "$work/out" || { cat "$work/out"; exit 1; }

success "A failed build records which compiler and configuration made it"
