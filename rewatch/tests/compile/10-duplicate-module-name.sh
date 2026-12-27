#!/bin/bash
cd $(dirname $0)
source "../utils.sh"
cd ../../testrepo

bold "Test: It should show an error for duplicate module names"

rewatch clean &> /dev/null
rewatch build &> /dev/null

mkdir -p packages/main/src/dupe-a packages/main/src/dupe-b
echo 'let value = 1' > packages/main/src/dupe-a/DuplicateModule.res
echo 'let value = 2' > packages/main/src/dupe-b/DuplicateModule.res
rewatch build &> ../tests/snapshots/duplicate-module-name.txt
normalize_paths ../tests/snapshots/duplicate-module-name.txt
rm -rf packages/main/src/dupe-a packages/main/src/dupe-b

rewatch build &> /dev/null

# Check snapshot
if git diff --exit-code ../tests/snapshots/duplicate-module-name.txt &> /dev/null;
then
  success "Duplicate module name snapshot is correct"
else
  error "Duplicate module name snapshot changed"
  git diff ../tests/snapshots/duplicate-module-name.txt
  exit 1
fi

bold "Test: A module name belongs to one file of one package"

work=$(mktemp -d)
trap 'rm -r "$work"' EXIT

# package DIR NAME CONFIG: a package without files; CONFIG is more of its rescript.json.
package() {
  mkdir -p "$1"
  printf '{"name":"%s"}\n' "$2" > "$1/package.json"
  printf '{"name":"%s","package-specs":{"module":"esmodule","in-source":true},"suffix":".mjs",%s}\n' \
    "$2" "$3" > "$1/rescript.json"
}
# file PATH TEXT
file() {
  mkdir -p "$(dirname "$1")"
  echo "$2" > "$1"
}
# project NAME: a project whose src/Use.res reads Foo, with the packages pa and pb.
project() {
  root="$work/$1"
  pa="$root/node_modules/pa"
  pb="$root/node_modules/pb"
  package "$root" root '"sources":["src",{"dir":"dev","type":"dev"}],"dependencies":["pa","pb"]'
  package "$pa" pa '"sources":"src"'
  package "$pb" pb '"sources":"src"'
  file "$root/src/Use.res" 'let who = Foo.who'
  file "$root/dev/Dev.res" 'let x = 1'
  file "$pa/src/InA.res" 'let x = 1'
  file "$pb/src/InB.res" 'let x = 1'
}
fail() {
  error "$1"
  cat "$work/out"
  exit 1
}
clean_build() {
  for lib in "$root/lib" "$pa/lib" "$pb/lib"; do
    if [ -d "$lib" ]; then rm -r "$lib"; fi
  done
  timeout 30 "$REWATCH_EXECUTABLE" build "$@" "$root" > "$work/out" 2>&1
}
# Several times: which file was met first differed from one process to the next.
# refused MODULE FIRST SECOND
refused() {
  for _ in 1 2 3 4 5 6 7 8; do
    if clean_build; then fail "$root: two files with one module name were built"; fi
    tr '\\' / < "$work/out" | grep -F "Duplicate module name: $1. Found in $2 and $3. " > /dev/null ||
      fail "$root: expected $1 in $2 and $3"
  done
}
# built FILE LINE: the build succeeds and LINE is in the JavaScript FILE.
built() {
  grep -qF "$2" "$root/$1" || { cat "$root/$1"; fail "$root: no '$2' in $1"; }
}

project same-path
file "$pa/src/Foo.res" 'let who = "pa"'
file "$pb/src/Foo.res" 'let who = "pb"'
refused Foo node_modules/pa/src/Foo.res node_modules/pb/src/Foo.res
file "$root/src/Foo.res" 'let who = "root"'
refused Foo node_modules/pa/src/Foo.res node_modules/pb/src/Foo.res

project other-path
package "$pb" pb '"sources":["src","lib2"]'
file "$pa/src/Foo.res" 'let who = "pa"'
file "$pb/lib2/Foo.res" 'let who = "pb"'
file "$pa/src/Last.res" 'let x = 1'
file "$pb/src/Last.res" 'let x = 1'
refused Foo node_modules/pa/src/Foo.res node_modules/pb/lib2/Foo.res

project interfaces
file "$pa/src/Foo.res" 'let who = "pa"'
file "$pb/src/Foo.res" 'let who = "pb"'
file "$pb/src/Foo.resi" 'let who: string'
refused Foo node_modules/pa/src/Foo.res node_modules/pb/src/Foo.res
file "$pa/src/Foo.resi" 'let who: string'
refused Foo node_modules/pa/src/Foo.res node_modules/pb/src/Foo.res

# An interface alone names no module, and is not that of another package's file.
project interface-alone
file "$pa/src/Foo.res" 'let who = 1'
file "$pb/src/Foo.resi" 'let who: string'
for _ in 1 2 3 4; do
  clean_build || fail "an interface alone is skipped"
  grep -qF "no implementation file found for interface file (skipping): src/Foo.resi" "$work/out" ||
    fail "no warning for an interface alone"
done
built src/Use.mjs '"pa/src/Foo.mjs"'

# Several of them are reported in the order of their paths, in every build.
project interfaces-alone
file "$pa/src/Foo.res" 'let who = 1'
for name in E B D A C; do file "$pa/src/Lone$name.resi" 'let x: int'; done
for _ in 1 2 3 4 5 6 7 8; do
  clean_build || fail "interfaces alone are skipped"
  order=$(sed -n 's/.*(skipping): .*Lone\(.\)\.resi.*/\1/p' "$work/out" | tr -d '\n')
  [ "$order" = ABCDE ] || fail "interfaces alone in the order '$order'"
done

project namespaces
package "$pa" pa '"sources":"src","namespace":"Foo"'
file "$pb/src/Foo.res" 'let who = "pb"'
refused Foo node_modules/pa/rescript.json node_modules/pb/src/Foo.res
rm "$pb/src/Foo.res"
package "$pb" pb '"sources":"src","namespace":"Foo"'
refused Foo node_modules/pa/rescript.json node_modules/pb/rescript.json

project dev-sources
file "$pa/src/Foo.res" 'let who = "pa"'
file "$root/dev/Foo.res" 'let who = "dev"'
refused Foo dev/Foo.res node_modules/pa/src/Foo.res
clean_build --prod || fail "a production build has no dev sources"

# A dev folder inside a folder that is read with its subfolders is a dev folder
# in every build: its files can use a dev dependency.
project dev-inside
package "$root" root '"sources":[{"dir":"src","subdirs":true},{"dir":"src/dev","type":"dev"}],"dev-dependencies":["pb"]'
file "$root/src/Use.res" 'let x = 1'
file "$root/src/dev/Dev.res" 'let who = Foo.who'
file "$pb/src/Foo.res" 'let who = "pb"'
for _ in 1 2 3 4 5 6 7 8; do
  clean_build || fail "a dev folder inside a source folder"
done

# A file that moves to the other package between two builds.
project moved
file "$pa/src/Foo.res" 'let who = "pa"'
clean_build || fail "the first build"
built src/Use.mjs '"pa/src/Foo.mjs"'
mv "$pa/src/Foo.res" "$pb/src/Foo.res"
timeout 30 "$REWATCH_EXECUTABLE" build "$root" > "$work/out" 2>&1 || fail "the build after the move"
built src/Use.mjs '"pb/src/Foo.mjs"'
if [ -e "$pa/src/Foo.mjs" ]; then fail "the JavaScript of the moved file is still there"; fi

# Several installed copies of one package: only one is built, the root's own
# when the root depends on the package, else that of the first dependent.
project copies
for copy in pa pb; do
  package "$root/node_modules/$copy" $copy '"sources":"src","dependencies":["pc"]'
  package "$root/node_modules/$copy/node_modules/pc" pc '"sources":"src"'
  file "$root/node_modules/$copy/node_modules/pc/src/Foo.res" "let who = \"$copy\""
done
# copy_built DIR: four builds write the JavaScript of the copy in DIR alone.
copy_built() {
  for _ in 1 2 3 4; do
    clean_build || fail "copies of one package"
    find "$root" -name Foo.mjs > "$work/out"
    [ "$(cat "$work/out")" = "$root/$1/src/Foo.mjs" ] || fail "not the copy in $1"
  done
}
rm "$root/src/Use.res"
copy_built node_modules/pa/node_modules/pc
rm "$root/node_modules/pa/node_modules/pc/src/Foo.mjs"
package "$root" root '"sources":"src","dependencies":["pa","pb","pc"]'
package "$root/node_modules/pc" pc '"sources":"src"'
file "$root/node_modules/pc/src/Foo.res" 'let who = "root"'
copy_built node_modules/pc

# Two folders whose package.json has one name, as an npm alias of another
# version has: still two packages. One folder under two names is one.
project one-name
for name in pa pb; do
  printf '{"name":"pc"}\n' > "$root/node_modules/$name/package.json"
  file "$root/node_modules/$name/src/Foo.res" "let who = \"$name\""
done
refused Foo node_modules/pa/src/Foo.res node_modules/pb/src/Foo.res
package "$pb" pb '"sources":["src","lib2"]'
printf '{"name":"pc"}\n' > "$pb/package.json"
file "$pb/lib2/Foo.res" 'let who = "pb"'
rm "$pb/src/Foo.res"
refused Foo node_modules/pa/src/Foo.res node_modules/pb/lib2/Foo.res

# The first of them does not have the file: the message names the one that has.
project one-name-first-without
printf '{"name":"pc"}\n' > "$pa/package.json"
printf '{"name":"pc"}\n' > "$pb/package.json"
package "$root" root '"sources":"src","dependencies":["pa","pb","pz"]'
package "$root/node_modules/pz" pz '"sources":"src"'
file "$pb/src/Foo.res" 'let who = "pb"'
file "$root/node_modules/pz/src/Foo.res" 'let who = "pz"'
refused Foo node_modules/pb/src/Foo.res node_modules/pz/src/Foo.res

if ! is_windows; then
  project one-folder
  file "$pa/src/Foo.res" 'let who = "pa"'
  file "$pa/src/Foo.resi" 'let who: string'
  mv "$pb" "$root/unused-pb"
  ln -s pa "$pb"
  clean_build || fail "one folder under two names"
  built src/Use.mjs 'src/Foo.mjs"'
fi

# A watcher reports a file that is added with the name of another package's
# module, stays, and builds again when the file is gone.
project watched
file "$pa/src/Foo.res" 'let who = "pa"'
"$REWATCH_EXECUTABLE" watch "$root" > "$work/out" 2>&1 &
watcher=$!
stop_watcher() {
  (cd "$root" && exit_watcher) || true
  kill "$watcher" 2> /dev/null || true
  wait "$watcher" 2> /dev/null || true
}
trap 'stop_watcher; rm -r "$work"' EXIT
wait_for_pattern "$work/out" "Finished initial compilation" || fail "the watcher did not start"
file "$root/src/Foo.res" 'let who = "root"'
wait_for_pattern "$work/out" "Duplicate module name: Foo. Found in " ||
  fail "the watcher did not report the added file"
rm "$root/src/Foo.res"
file "$root/src/After.res" 'let who = Foo.who'
wait_for_file "$root/src/After.mjs" || fail "the watcher did not build after the file was gone"
grep -qF '"pa/src/Foo.mjs"' "$root/src/After.mjs" || fail "the watcher took another file"

success "Two files with one module name are refused, whichever package they are in"
