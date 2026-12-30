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

runs() {
  node --preserve-symlinks "$root/first/src/Main.${1}" > /dev/null || { error "$2: the first project does not run"; exit 1; }
  node --preserve-symlinks "$root/second/src/Main.cjs" > /dev/null || { error "$2: the second project does not run"; exit 1; }
}
# Another text, the same meaning.
change() {
  printf '\n' >> "$root/$1/rescript.json"
}

# The configurations of both change, as after a pull. The order of the builds
# makes no difference.
for order in 'first second' 'second first'; do
  read -r one other <<< "$order"
  change first
  change second
  build "$one"
  build "$other"
  runs js "Both configurations changed, then $order"
  build "$one"
  runs js "Both configurations changed, then $order $one"
done
success "The configurations of both projects change"

# The configuration of the package changes too: the record is started again.
for order in 'first second' 'second first'; do
  read -r one other <<< "$order"
  build "$one"
  change "$other"
  build "$other"
  build "$one"
  change shared
  build "$other"
  runs js "The package's configuration changed, then $other"
  change first
  build first
  build second
  runs js "The package's configuration changed, then both"
done
success "The configuration of the package changes"

gone() {
  local file
  for file in "$root"/shared/src/"$1".*js; do
    [[ ! -e "$file" ]] || { error "$2: $(basename "$file") is still there"; exit 1; }
  done
}
# A source takes its outputs for both projects with it.
build first
build second
[[ -f "$root/shared/src/Other.js" && -f "$root/shared/src/Other.cjs" ]] || { error 'Other was not built'; exit 1; }
rm "$root/shared/src/Other.res"
build first
gone Other 'A source was deleted'
success "The outputs of a deleted source go for both projects"

# A project that is not there loses nothing that has a source, and no more
# than one that is there keeps the outputs of a deleted source.
printf 'let value = 3\n' > "$root/shared/src/Third.res"
build first
build second
mv "$root/second" "$root/away"
build first
mv "$root/away" "$root/second"
runs js 'A project was away for one build'
[[ -f "$root/shared/src/Third.cjs" ]] || { error 'The files of a project that was away are gone'; exit 1; }
mv "$root/second" "$root/away"
rm "$root/shared/src/Third.res"
build first
gone Third 'A source was deleted while a project was away'
mv "$root/away" "$root/second"
build second
grep -q 'Compiled 0 modules' "$root/out" && { error 'A project that came back was not compiled'; exit 1; }
runs js 'A project came back'
success "A project that is moved away and back still runs"

# What one project compiled is not done for the other.
printf 'let value = 4\n' > "$root/shared/src/Shared.res"
printf 'let more = Shared.value + 1\n' > "$root/shared/src/User.res"
build first
build second
build first
grep -q 'Compiled 0 modules' "$root/out" || { cat "$root/out"; error 'Two builds of the same text undo each other'; exit 1; }
printf 'let value = "five"\n' > "$root/shared/src/Shared.res"
printf 'let more = Shared.value\n' > "$root/shared/src/User.res"
change second
build second
build first
for file in Shared.js Shared.cjs; do
  grep -q 'five' "$root/shared/src/$file" || { error "$file is of the text before the edit"; exit 1; }
done
build second
grep -q 'Compiled 0 modules' "$root/out" || { cat "$root/out"; error 'Two builds of the same text undo each other'; exit 1; }
success "Each project compiles an edit of the package"

# A module of a project is compiled against the package as the other project
# left it: with the other module system, but the same interface.
printf 'let value = "six"\n' > "$root/shared/src/Shared.res"
build first
build second
printf 'Console.log2(1, Shared.value)\n' > "$root/first/src/Main.res"
build first
grep -q 'Compiled 1 module$' "$root/out" || { cat "$root/out"; error 'The package is compiled again for an edit of its user'; exit 1; }
runs js 'An edit of a module of the first project'
success "An edit in one project compiles that module only"

# A project that is built through a link is the same project.
ln -s first "$root/link"
build first
(cd "$root" && "$REWATCH_EXECUTABLE" build link > "$root/out" 2>&1) || { cat "$root/out"; exit 1; }
grep -q 'Compiled 0 modules' "$root/out" || { cat "$root/out"; error 'A build through a link compiles again'; exit 1; }
sed 's/"\.js"/".mjs"/' "$root/first/rescript.json" > "$root/first/new.json"
mv "$root/first/new.json" "$root/first/rescript.json"
build first
[[ -f "$root/shared/src/Shared.mjs" ]] || { error 'The new suffix was not used'; exit 1; }
[[ ! -e "$root/shared/src/Shared.js" ]] || { error 'The output with the old suffix is kept for the link'; exit 1; }
success "A project behind a link is the project itself"

# Two projects with the same output files, and a source that moves with its time:
# what is compiled for one is there for the other, but not in the other's own
# modules, which name the path.
sed -e 's/"second"/"third"/' "$root/second/rescript.json" > "$root/third.json"
mkdir -p "$root/third/src" "$root/third/node_modules" "$root/shared/src/moved"
mv "$root/third.json" "$root/third/rescript.json"
ln -s ../../shared "$root/third/node_modules/shared"
printf 'Console.log(Shared.value)\n' > "$root/third/src/Main.res"
printf '{"name":"shared","sources":{"dir":"src","subdirs":true}}\n' > "$root/shared/rescript.json"
build second
build third
move() {
  mv "$root/shared/src/$1Shared.res" "$root/shared/src/$2Shared.res"
}
third_runs() {
  node --preserve-symlinks "$root/third/src/Main.cjs" > /dev/null || { error "$1: the third project does not run"; exit 1; }
}
move '' moved/
build second
build third
third_runs 'A source moved'
build third
grep -q 'Compiled 0 modules' "$root/out" || { cat "$root/out"; error 'A moved source is compiled again and again'; exit 1; }
# The same while the third project is away.
mv "$root/third" "$root/away"
move moved/ ''
build second
mv "$root/away" "$root/third"
build third
third_runs 'A source moved while the project was away'
success "A source that moves is found by each project"
