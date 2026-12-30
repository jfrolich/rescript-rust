#!/bin/bash
set -eu
cd "$(dirname "$0")"
source ../utils.sh

bold "Test: a build sees what a build started in one of its packages compiled"
work=$(mktemp -d)
trap 'rm -r "$work"' EXIT

# A workspace in which `user` uses `lib`, and a project outside it, `other`,
# that uses `lib` too and may write other files.
write_workspace() {
  mkdir -p "$1/packages/lib/src" "$1/packages/user/src" "$1/other/src" "$1/node_modules"
  printf '{"name":"ws","dependencies":["lib","user"],%s}\n' "$esmodule" > "$1/rescript.json"
  printf '{"name":"lib","sources":"src","warnings":{"error":"+26"}}\n' > "$1/packages/lib/rescript.json"
  printf '{"name":"user","sources":"src","dependencies":["lib"]}\n' > "$1/packages/user/rescript.json"
  printf '{"name":"other","sources":"src","dependencies":["lib"],%s}\n' "$2" > "$1/other/rescript.json"
  printf 'let count = 12\nlet enabled = true\n' > "$1/packages/lib/src/Lib.res"
  printf 'let count = Lib.count\nlet text = () => Lib.enabled ? "on" : "off"\n' > "$1/packages/user/src/User.res"
  printf 'let count = Lib.count\n' > "$1/other/src/Other.res"
  for package in lib user; do ln -s "../packages/$package" "$1/node_modules/$package"; done
}
esmodule='"package-specs":{"module":"esmodule","in-source":true},"suffix":".mjs"'
commonjs='"package-specs":{"module":"commonjs","in-source":true},"suffix":".js"'

build() {
  timeout 10 "$REWATCH_EXECUTABLE" build "$1" > "$work/out" 2>&1
}
fail() {
  echo "$1"
  cat "$work/out"
  exit 1
}
checks=0
# The workspace is as a build of its sources from nothing leaves it, but for the
# `.js` files, which only the other project has and which stay, and the
# next build finds nothing to do and writes no record.
expect_as_clean() {
  checks=$((checks + 1))
  local clean="$work/clean-$checks"
  build "$1" || fail "$1: the build failed"
  write_workspace "$clean" "$esmodule"
  cp "$1/packages/lib/src/Lib.res" "$clean/packages/lib/src/Lib.res"
  cp "$1/packages/user/src/User.res" "$clean/packages/user/src/User.res"
  timeout 10 "$REWATCH_EXECUTABLE" build "$clean" > "$work/clean.out" 2>&1
  for package in lib user; do
    diff -r -x '*.js' "$clean/packages/$package/src" "$1/packages/$package/src" ||
      fail "$1: $package is not as a clean build leaves it"
  done
  find "$1" -name rescript.sqlite -exec cksum {} + | sort > "$work/records"
  build "$1" || fail "$1: the build without changes failed"
  grep -q 'Compiled 0 modules' "$work/out" || fail "$1: a build without changes compiled"
  find "$1" -name rescript.sqlite -exec cksum {} + | sort | diff "$work/records" - ||
    fail "$1: a build without changes wrote a record"
}

# A value that user modules read.
write_workspace "$work/value" "$esmodule"
build "$work/value"
printf 'let count = 12\nlet enabled = false\n' > "$work/value/packages/lib/src/Lib.res"
build "$work/value/packages/lib"
expect_as_clean "$work/value"

# A type: the build refuses what a clean build refuses.
write_workspace "$work/type" "$esmodule"
printf 'let count: int = Lib.count\n' > "$work/type/packages/user/src/User.res"
build "$work/type"
printf 'let count = "twelve"\n' > "$work/type/packages/lib/src/Lib.res"
build "$work/type/packages/lib"
build "$work/type" && fail "The build accepted a string for an int"
printf 'let count = 13\n' > "$work/type/packages/lib/src/Lib.res"
build "$work/type/packages/lib"
expect_as_clean "$work/type"

# The same for the package's user built alone, and for the root after both.
write_workspace "$work/user" "$esmodule"
build "$work/user"
printf 'let count = 14\nlet enabled = false\n' > "$work/user/packages/lib/src/Lib.res"
build "$work/user/packages/lib"
build "$work/user/packages/user"
grep -q '"off"' "$work/user/packages/user/src/User.mjs" || fail "The user built alone is stale"
expect_as_clean "$work/user"

# A build started in `user` reports nothing about `lib`, so the next build of
# the root still has to.
write_workspace "$work/warning" "$esmodule"
build "$work/warning"
printf 'let count = {\n  let unused = 1\n  12\n}\nlet enabled = true\n' > "$work/warning/packages/lib/src/Lib.res"
build "$work/warning/packages/user"
build "$work/warning" && fail "The build lost a warning that is an error"
printf 'let count = 12\nlet enabled = true\n' > "$work/warning/packages/lib/src/Lib.res"
expect_as_clean "$work/warning"

# A build started in `user` does not show a stored warning of `lib`, as a clean
# one does not, and the root's next build still does.
write_workspace "$work/stored" "$esmodule"
printf '{"name":"lib","sources":"src"}\n' > "$work/stored/packages/lib/rescript.json"
printf 'let count = {\n  let unused = 1\n  12\n}\nlet enabled = true\n' > "$work/stored/packages/lib/src/Lib.res"
build "$work/stored"
grep -q 'unused' "$work/out" || fail "No warning to store"
printf 'let more = 1\n' >> "$work/stored/packages/user/src/User.res"
build "$work/stored/packages/user"
grep -q 'unused' "$work/out" && fail "A build of user showed a warning of lib"
build "$work/stored"
grep -q 'unused' "$work/out" || fail "The root lost a stored warning"

# A project with other outputs builds the same package.
write_workspace "$work/outputs" "$commonjs"
mkdir "$work/outputs-roots"
mv "$work/outputs/other" "$work/outputs-roots/other"
ln -s "$work/outputs/node_modules" "$work/outputs-roots/node_modules"
build "$work/outputs"
build "$work/outputs-roots/other"
expect_as_clean "$work/outputs"
[ -f "$work/outputs/packages/lib/src/Lib.js" ] || fail "The output for the other project is gone"
printf 'let count = 15\nlet enabled = false\n' > "$work/outputs/packages/lib/src/Lib.res"
build "$work/outputs-roots/other"
expect_as_clean "$work/outputs"

success "A package built alone is seen by the builds of its users"

# Two projects outside the package that write the same files, each with a JSX
# module of its own: the files are those of the project that is built.
jsx="$work/jsx"
mkdir -p "$jsx/lib/src"
printf '{"name":"lib","sources":"src"}\n' > "$jsx/lib/rescript.json"
for name in Alpha Beta; do
  printf 'type element = string\ntype component<%sprops> = %sprops => element\nlet jsx = (component: component<%sprops>, props) => component(props) ++ "%s"\n' \
    "'" "'" "'" "$name" > "$jsx/lib/src/$name.res"
  mkdir -p "$jsx/$name/src" "$jsx/$name/node_modules"
  ln -s ../../lib "$jsx/$name/node_modules/lib"
  printf '{"name":"%s","sources":"src","dependencies":["lib"],"jsx":{"module":"%s"},%s}\n' \
    "$name" "$name" "$esmodule" > "$jsx/$name/rescript.json"
  printf 'Console.log(View.view)\n' > "$jsx/$name/src/Main$name.res"
done
printf 'module Item = {\n  type props = {size: int}\n  let make = props => Int.toString(props.size)\n}\nlet view = <Item size=1 />\n' \
  > "$jsx/lib/src/View.res"
for name in Alpha Beta Alpha Beta; do
  build "$jsx/$name" || fail "$name: the build failed"
  grep -q "$name.jsx(" "$jsx/lib/src/View.mjs" || { cat "$jsx/lib/src/View.mjs"; fail "View is not compiled with $name"; }
  build "$jsx/$name"
  grep -q 'Compiled 0 modules' "$work/out" || fail "$name: a build without changes compiled"
done
success "Two projects that write the same files with other JSX settings compile them again"
