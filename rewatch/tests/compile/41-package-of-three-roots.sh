#!/usr/bin/env bash
# Three projects that compile one package to different files. Whatever the other
# two did in between, a build leaves the files of its project as the sources
# give them, and no file that no project gives.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source "$here/../utils.sh"
case "$REWATCH_EXECUTABLE" in
  *rescript-ocaml.exe|*rescript-ocaml.js)
    echo 'The build record is that of the Rust executable.'
    exit 0
    ;;
esac
bold "Test: Three projects that use one package"

root=$(mktemp -d)
trap 'rm -r "$root"' EXIT
src="$root/shared/src"
mkdir -p "$src"
printf '{"name":"shared","sources":"src"}\n' > "$root/shared/rescript.json"
printf 'let value = 1\n' > "$src/Shared.res"
# configure NAME MODULE SUFFIX
configure() {
  printf '{"name":"%s","sources":"src","dependencies":["shared"],"package-specs":{"module":"%s","in-source":true},"suffix":"%s"}\n' \
    "$1" "$2" "$3" > "$root/$1/rescript.json"
}
# project NAME MODULE SUFFIX
project() {
  mkdir -p "$root/$1/src" "$root/$1/node_modules"
  ln -s ../../shared "$root/$1/node_modules/shared"
  configure "$@"
  printf 'Console.log(Shared.value)\n' > "$root/$1/src/Main.res"
}
project first esmodule .mjs
project second commonjs .cjs
project third commonjs .js
fail() {
  cat "$root/out"
  error "$1"
  exit 1
}
build() {
  local name
  for name in "$@"; do
    (cd "$root/$name" && "$REWATCH_EXECUTABLE" build > "$root/out" 2>&1) || fail "$name does not build"
  done
}
# has FILE TEXT WHAT
has() {
  grep -q "$2" "$src/$1" || fail "$3: $1 does not have '$2'"
}

# The third project's last build was before the edit. Two others compile it, one
# after the other: neither did it for the third.
build first second third
printf 'let value = 2\n' > "$src/Shared.res"
build first second third
for suffix in mjs cjs js; do
  has "Shared.$suffix" 'value = 2;' 'An edit'
done
success "An edit that two projects compiled is compiled for the third"

# Only the interface changes, and it changes what is exported.
printf 'let value: int\n' > "$src/Shared.resi"
printf 'let value = 2\nlet other = 7\n' > "$src/Shared.res"
build first second third
printf 'let value: int\nlet other: int\n' > "$src/Shared.resi"
build first second third
for suffix in mjs cjs js; do
  has "Shared.$suffix" other 'An edit of an interface'
done
success "An edit of an interface is compiled for each project"

# A cleaned record still knows which files there are: the package's
# configuration changes, and with it the suffix of a project.
printf '\n' >> "$root/shared/rescript.json"
configure first esmodule .res.mjs
build first
[[ -f "$src/Shared.res.mjs" ]] || fail 'The new suffix was not used'
[[ ! -e "$src/Shared.mjs" ]] || fail 'The output with the old suffix is still there'
[[ -f "$src/Shared.cjs" && -f "$src/Shared.js" ]] || fail 'The outputs of the other projects are gone'
success "The package and the suffix of a project change at once"

# A build that stops at a syntax error is not recorded, but a source that is
# gone takes its outputs with it.
build second third
printf 'let gone = 1\n' > "$src/Gone.res"
build first second third
rm "$src/Gone.res"
printf 'let = (\n' > "$src/Broken.res"
(cd "$root/first" && "$REWATCH_EXECUTABLE" build > "$root/out" 2>&1) && fail 'A syntax error was accepted'
for suffix in res.mjs cjs js; do
  [[ ! -e "$src/Gone.$suffix" ]] || fail "Gone.$suffix is still there after a build that stopped"
done
rm "$src/Broken.res"
build first second third
success "A deleted source takes its outputs with it when the build stops"

# Only what genType wrote goes with a source.
printf '{"name":"shared","sources":"src","gentypeconfig":{"language":"typescript"}}\n' > "$root/shared/rescript.json"
printf '@genType\nlet value = 1\n' > "$src/Typed.res"
printf 'let value = 1\n' > "$src/Plain.res"
build first
# After the build, because genType removes the file of a module it writes none for.
printf 'export const mine = 1;\n' > "$src/Plain.gen.tsx"
[[ -f "$src/Typed.gen.tsx" ]] || fail 'genType wrote nothing'
rm "$src/Typed.res" "$src/Plain.res"
build first
[[ ! -e "$src/Typed.gen.tsx" ]] || fail 'The genType file of a deleted source is still there'
[[ -f "$src/Plain.gen.tsx" ]] || fail 'A file that genType did not write is gone'
success "A genType file somebody else wrote stays"
