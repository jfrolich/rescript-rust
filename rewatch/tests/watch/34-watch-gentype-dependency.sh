#!/usr/bin/env bash
# The imports GenType writes of a dependency's types follow the dependency's sources in
# watch mode: a file that moves, and a namespace that is added.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source "$here/../utils.sh"
case "$REWATCH_EXECUTABLE" in
  *rescript-ocaml.exe|*rescript-ocaml.js)
    echo 'Watches the build in process, whose modules GenType is given.'
    exit 0
    ;;
esac
bold "Test: GenType imports follow a dependency's sources"

work=$(mktemp -d)
log="$work/watch.log"
pid=''
trap 'status=$?; if [[ $status != 0 ]]; then tail -n 60 "$log"; cat "$work/project/src/Use.gen.tsx"; fi; if [[ -n $pid ]]; then kill "$pid" 2>/dev/null || true; wait "$pid" 2>/dev/null || true; fi; rm -r "$work"' EXIT

mkdir -p "$work/project/src" "$work/project/packages/shapes/src/part" "$work/project/node_modules"
cd "$work/project"
ln -s ../packages/shapes node_modules/shapes
cat > rescript.json <<'JSON'
{"name":"gentype-dependency","sources":"src","dependencies":["shapes"],"gentypeconfig":{},"package-specs":{"module":"esmodule","in-source":true},"suffix":".mjs"}
JSON
printf '{"name":"gentype-dependency","version":"0.0.0"}\n' > package.json
printf '{"name":"shapes","sources":{"dir":"src","subdirs":true}}\n' > packages/shapes/rescript.json
printf '{"name":"shapes","version":"0.0.0"}\n' > packages/shapes/package.json
printf 'type free = {q: int}\n' > packages/shapes/src/Shape.res
printf '@genType let g = (x: Shape.free) => x\n' > src/Use.res

"$REWATCH_EXECUTABLE" watch > "$log" 2>&1 &
pid=$!

# Wait until the generated file imports from $1.
imports_from() {
  local waited=0
  until grep -qF "from '$1'" src/Use.gen.tsx 2>/dev/null; do
    waited=$((waited + 1))
    [[ $waited -lt 300 ]] || { error "no import from $1"; exit 1; }
    sleep 0.1
  done
}

imports_from 'shapes/src/Shape.gen'
success "The import names the package and the directory"

mv packages/shapes/src/Shape.res packages/shapes/src/part/Shape.res
imports_from 'shapes/src/part/Shape.gen'
success "It follows a source that moves"

printf 'type free = {q: string}\n' > packages/shapes/src/part/Shape.res
printf '@genType let g = (x: Shape.free, _y: int) => x\n' > src/Use.res
wait_for_pattern_count src/Use.gen.tsx '_y:number' 1 30
imports_from 'shapes/src/part/Shape.gen'
success "It stays when both are edited"

printf '{"name":"shapes","sources":{"dir":"src","subdirs":true},"namespace":true}\n' > packages/shapes/rescript.json
printf '@genType let g = (x: Shapes.Shape.free) => x\n' > src/Use.res
imports_from 'shapes/Shapes.gen'
success "It names the namespace a dependency gets"

exit_watcher
wait "$pid"
pid=''
