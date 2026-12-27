#!/bin/bash
cd $(dirname $0)
source "../utils.sh"

bold "Test: A package installed under an npm alias builds"

work=$(mktemp -d)
trap 'rm -r "$work"' EXIT

# package DIR NAME CONFIG: NAME is that of package.json and rescript.json, DIR
# ends in the installed name; CONFIG is more of rescript.json.
package() {
  mkdir -p "$1/src"
  printf '{"name":"%s"}\n' "$2" > "$1/package.json"
  printf '{"name":"%s","package-specs":{"module":"esmodule","in-source":true},"suffix":".mjs","sources":"src"%s}\n' \
    "$2" "$3" > "$1/rescript.json"
}
fail() {
  error "$1"
  cat "$work/out"
  exit 1
}
build() {
  timeout 30 "$REWATCH_EXECUTABLE" build "$root" > "$work/out" 2>&1
}
# imports FILE SPECIFIER
imports() {
  grep -qF "from \"$2\"" "$root/$1" || { cat "$root/$1"; fail "$root: $1 does not import $2"; }
}
# The JavaScript runs only when every import finds its package.
runs() {
  [ "$(cd "$root" && node src/Use.mjs)" = "$1" ] || fail "$root: src/Use.mjs does not print $1"
}

root="$work/alone"
package "$root" root ',"dependencies":["pc-old"]'
package "$root/node_modules/pc-old" pc
echo 'let who = "old"' > "$root/node_modules/pc-old/src/Foo.res"
echo 'Console.log(Foo.who)' > "$root/src/Use.res"
build || fail "an alias alone"
imports src/Use.mjs pc-old/src/Foo.mjs
runs old
build || fail "a second build"
grep -qE "up to date|Compiled 0 modules" "$work/out" || fail "a second build compiled something"
echo 'let who = "edited"' > "$root/node_modules/pc-old/src/Foo.res"
build || fail "a build after an edit"
runs edited

# Beside the package itself, of another version.
root="$work/beside"
package "$root" root ',"dependencies":["pc","pc-old"]'
for name in pc pc-old; do package "$root/node_modules/$name" pc; done
echo 'let who = "new"' > "$root/node_modules/pc/src/New.res"
echo 'let who = "old"' > "$root/node_modules/pc-old/src/Old.res"
echo 'Console.log(New.who ++ Old.who)' > "$root/src/Use.res"
build || fail "an alias beside the package"
imports src/Use.mjs pc/src/New.mjs
imports src/Use.mjs pc-old/src/Old.mjs
runs newold
echo 'let who = "new"' > "$root/node_modules/pc/src/Old.res"
if build; then fail "a module of both was built"; fi
tr '\\' / < "$work/out" |
  grep -qF "Duplicate module name: Old. Found in node_modules/pc/src/Old.res and node_modules/pc-old/src/Old.res." ||
  fail "a module of both"

# The namespace is that of the package's own name.
for namespace in true '"Lib"'; do
  root="$work/namespace-$([ "$namespace" = true ] && echo Pc || echo Lib)"
  package "$root" root ',"dependencies":["pc-old"]'
  package "$root/node_modules/pc-old" pc ",\"namespace\":$namespace"
  echo 'let who = "inner"' > "$root/node_modules/pc-old/src/Inner.res"
  echo 'let who = Inner.who' > "$root/node_modules/pc-old/src/Foo.res"
  echo "Console.log(${root##*-}.Foo.who)" > "$root/src/Use.res"
  build || fail "an alias with a namespace"
  runs inner
done

# A dependency's dependency, and a package the alias itself needs.
root="$work/of-a-dependency"
package "$root" root ',"dependencies":["pa"]'
package "$root/node_modules/pa" pa ',"dependencies":["pc-old"]'
package "$root/node_modules/pc-old" pc ',"dependencies":["pd"]'
package "$root/node_modules/pd" pd
echo 'let who = "pd"' > "$root/node_modules/pd/src/Bar.res"
echo 'let who = Bar.who' > "$root/node_modules/pc-old/src/Foo.res"
echo 'let who = Foo.who' > "$root/node_modules/pa/src/InA.res"
echo 'Console.log(InA.who)' > "$root/src/Use.res"
build || fail "an alias of a dependency"
imports node_modules/pa/src/InA.mjs pc-old/src/Foo.mjs
runs pd

# A list of allowed dependents names the alias's package by its own name.
printf '{"name":"pd","package-specs":{"module":"esmodule","in-source":true},"suffix":".mjs","sources":"src","allowed-dependents":["%s"]}\n' \
  pc > "$root/node_modules/pd/rescript.json"
build || fail "an allowed dependent under an alias"
sed 's/"pc"/"other"/' "$root/node_modules/pd/rescript.json" > "$work/config"
cp "$work/config" "$root/node_modules/pd/rescript.json"
if build; then fail "a dependent that is not allowed was built"; fi

# One folder installed under two names, by a link beside it or above it, is one
# package. As two, both wrote its build record and each took the output of the
# other for that of a source that is gone: files were missing after an edit,
# or stayed after their source was deleted.
# outputs FILE...: the JavaScript of the package, no more and no less.
outputs() {
  [ "$(cd "$folder/src" && ls | grep '[.]mjs$' | tr '\n' ' ')" = "$* " ] ||
    fail "$root: $(ls "$folder/src") instead of $*"
  if grep -q "Could not record" "$work/out"; then fail "the build state was not recorded"; fi
}
one_folder() {
  for round in 1 2 3 4 5 6; do
    echo 'let who = "one"' > "$folder/src/Foo.res"
    echo 'let more = Foo.who' > "$folder/src/More.res"
    timeout 30 "$REWATCH_EXECUTABLE" clean "$root" > "$work/out" 2>&1 || fail "clean"
    build || fail "one folder under two names"
    outputs Foo.mjs More.mjs
    runs oneone
    echo "let who = \"$round\"" > "$folder/src/Foo.res"
    build || fail "an edit in one folder under two names"
    outputs Foo.mjs More.mjs
    runs "$round$round"
    mv "$folder/src/More.res" "$folder/src/Other.res"
    build || fail "a renamed file in one folder under two names"
    outputs Foo.mjs Other.mjs
    rm "$folder/src/Other.res"
    build || fail "a deleted file in one folder under two names"
    outputs Foo.mjs
    build || fail "one folder under two names, again"
    outputs Foo.mjs
    grep -qE "up to date|Compiled 0 modules" "$work/out" || fail "one folder under two names compiled again"
  done
}
if ! is_windows; then
  for names in "pc a-alias" "@b/pc @a/pc"; do
    set -- $names
    root="$work/one-folder-$(dirname "$1" | tr -d .@)"
    folder="$root/node_modules/$1"
    package "$root" root ",\"dependencies\":[\"$2\",\"pa\"]"
    package "$root/node_modules/pa" pa ",\"dependencies\":[\"$1\"]"
    package "$folder" "$1"
    if [ "$2" = a-alias ]; then ln -s pc "$root/node_modules/a-alias"; else ln -s @b "$root/node_modules/@a"; fi
    echo 'let who = Foo.who' > "$root/node_modules/pa/src/InA.res"
    echo 'Console.log(Foo.who ++ InA.who)' > "$root/src/Use.res"
    one_folder
  done

  # A workspace package that the root names by a link, another by its name.
  root="$work/workspace"
  package "$root" root ',"dependencies":["a-alias","pa"]'
  package "$root/packages/pc" pc
  package "$root/packages/pa" pa ',"dependencies":["pc"]'
  mkdir "$root/node_modules"
  for name in pa pc; do ln -s "../packages/$name" "$root/node_modules/$name"; done
  ln -s ../packages/pc "$root/node_modules/a-alias"
  echo 'let   who   =   "one"' > "$root/packages/pc/src/Foo.res"
  (cd "$root" && timeout 30 "$REWATCH_EXECUTABLE" format) > "$work/out" 2>&1 || fail "format"
  [ "$(cat "$root/packages/pc/src/Foo.res")" = 'let who = "one"' ] ||
    fail "a workspace package under two names was not formatted"
fi

success "Packages installed under an npm alias build"
