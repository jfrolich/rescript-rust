#!/usr/bin/env bash
# The packages are recorded in parallel, and the record of a package that this
# build does not go on from is read then, in parallel too. A lock held over that
# read stopped the build for good.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source "$here/../utils.sh"
case "$REWATCH_EXECUTABLE" in
  *rescript-ocaml.exe|*rescript-ocaml.js)
    echo 'The build record is that of the Rust executable.'
    exit 0
    ;;
esac
bold "Test: The records of many packages are written at once"

root=$(mktemp -d)
trap 'rm -r "$root"' EXIT
cat > "$root/test.mjs" <<'JS'
import assert from "node:assert/strict";
import {spawnSync} from "node:child_process";
import fs from "node:fs";
import path from "node:path";

const root = process.argv[2];
const names = Array.from({length: 30}, (_, n) => `dep${n}`);
const write = (file, text) => {
  fs.mkdirSync(path.dirname(path.join(root, file)), {recursive: true});
  fs.writeFileSync(path.join(root, file), text);
};
const configure = round => {
  for (const name of names) {
    write(`node_modules/${name}/rescript.json`, `{"name":"${name}","sources":"src"}${"\n".repeat(round)}`);
  }
};
function build(threads, what, status = 0) {
  // Far more than it takes, and far less than the limit of the suite.
  const result = spawnSync(process.env.REWATCH_EXECUTABLE, ["build"], {
    cwd: root, encoding: "utf8", timeout: 30000, killSignal: "SIGKILL",
    env: {...process.env, RAYON_NUM_THREADS: String(threads)},
  });
  assert.notEqual(result.error?.code, "ETIMEDOUT", `${what}, ${threads} threads: the build does not end`);
  assert.ifError(result.error);
  assert.equal(result.status, status, result.stdout + result.stderr);
}

write("rescript.json", JSON.stringify({name: "many", sources: "src", dependencies: names}));
write("src/Main.res", "let value = 1\n");
for (const name of names) {
  const letter = name.toUpperCase();
  for (let n = 0; n < 4; n++) write(`node_modules/${name}/src/${letter}_${n}.res`, `let value = ${n}\n`);
}
configure(0);
build(4, "The first build");
for (let round = 1; round <= 8; round++) {
  const threads = [2, 4][round % 2];
  // Each package starts a new record and keeps what the old one says of roots.
  configure(round);
  build(threads, "Every configuration changed");
  // An error has everything compiled once more, without the records.
  write("src/Main.res", 'let value: int = "one"\n');
  build(threads, "An error", 1);
  write("src/Main.res", `let value = ${round}\n`);
  build(threads, "The error repaired");
}
JS

node "$root/test.mjs" "$root" || { error "The records of many packages are not written"; exit 1; }
success "The records of many packages are written at once"
