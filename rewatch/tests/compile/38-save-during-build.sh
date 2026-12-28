#!/usr/bin/env bash
# A file that is saved while a build compiles it is compiled again by the next
# build. Its output is newer than the save, but of the text before it.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd)
source "$here/../utils.sh"
case "$REWATCH_EXECUTABLE" in
  *rescript-ocaml.exe|*rescript-ocaml.js)
    echo 'The build record is that of the Rust executable.'
    exit 0
    ;;
esac
bold "Test: A file saved while it is compiled is compiled again"

root=$(mktemp -d)
trap 'rm -r "$root"' EXIT
cat > "$root/test.mjs" <<'JS'
import assert from "node:assert/strict";
import {spawn, spawnSync} from "node:child_process";
import fs from "node:fs";
import path from "node:path";

const root = process.argv[2];
const executable = process.env.REWATCH_EXECUTABLE;
const at = file => path.join(root, file);
const read = file => fs.readFileSync(at(file), "utf8");
const has = (file, text) => fs.existsSync(at(file)) && read(file).includes(text);
const time = file => fs.statSync(at(file)).mtimeMs;
const record = () => fs.readFileSync(at("lib/rescript/rescript.sqlite"));
const flags = '@@config({flags: ["-bs-cross-module-opt"]})\n';
const config = {
  name: "saves", sources: "src", dependencies: ["dep"], suffix: ".mjs", warnings: {number: "-a"},
  sourceMap: {enabled: "always", mode: "linked"},
};
async function until(what, condition) {
  const end = Date.now() + 60000;
  while (!condition()) {
    if (Date.now() > end) throw new Error(`Not within a minute: ${what}`);
    await new Promise(resolve => setTimeout(resolve, 1));
  }
}
function build(expected) {
  const result = spawnSync(executable, ["build"], {cwd: root, encoding: "utf8", timeout: 60000});
  assert.ifError(result.error);
  assert.equal(result.status, 0, result.stdout + result.stderr);
  if (expected !== undefined) assert.match(result.stdout, expected);
}
function noOp(what) {
  const before = record();
  build(/Compiled 0 modules|up to date/);
  assert.ok(record().equals(before), `${what}: a build of nothing wrote the record`);
}

fs.mkdirSync(at("src"));
const writeConfig = (module, more = {}) => fs.writeFileSync(at("rescript.json"),
  JSON.stringify({...config, "package-specs": {module, "in-source": true}, ...more}));
writeConfig("esmodule");
fs.mkdirSync(at("node_modules/dep/src"), {recursive: true});
fs.writeFileSync(at("node_modules/dep/rescript.json"), '{"name":"dep","sources":"src"}');
fs.writeFileSync(at("node_modules/dep/src/Dep.res"), "let value = 1\n");
// The configuration of the root says how its dependencies are compiled too.
function compiledAs(text, what) {
  for (const file of ["src/Small.mjs", "node_modules/dep/src/Dep.mjs"]) {
    assert.ok(has(file, text), `${file} is not of the configuration saved ${what}`);
  }
}
// Long enough that its output comes after that of `Small`.
const lines = Array.from({length: 3000}, (_, k) =>
  `let f${k} = (a, b) => switch a { | Some(x) => x + b * ${k} | None => b }\n`).join("");
const writeBig = value => fs.writeFileSync(at("src/Big.res"), `${lines}let value = ${value}\n`);
const writeSmall = value => fs.writeFileSync(at("src/Small.res"), `let value = ${value}\n`);

// The sources are read before the first output is written, so a save of `Big`
// once `Small` is written comes after it was read. Whether it came before the
// output of `Big` shows afterwards; if not, once more.
async function saveWhileCompiled(round, finished) {
  for (let tries = 1; tries <= 20; tries++) {
    const [old, small, saved] = [`${round}${tries}1`, `${round}${tries}2`, `${round}${tries}3`];
    writeBig(old);
    writeSmall(small);
    const done = finished();
    await until("the output of Small", () => has("src/Small.mjs", `value = ${small};`));
    const compiled = has("src/Big.mjs", `value = ${old};`);
    writeBig(saved);
    await done(old, saved);
    if (!compiled) return saved;
  }
  throw new Error("No save came while Big was compiled");
}

const saved = await saveWhileCompiled(1, () => {
  const child = spawn(executable, ["build"], {cwd: root, stdio: "ignore"});
  const exited = new Promise(resolve => child.on("exit", resolve));
  return async () => assert.equal(await exited, 0);
});
build();
assert.ok(has("src/Big.mjs", `value = ${saved};`), "The next build kept the output of the text before the save");
noOp("After a save during a build");
console.log("- ok: a build");

// The configuration is read before every source. `Big` keeps the build going
// for a while after the output of `Small`.
async function configureWhileCompiled(value, ...saved) {
  writeBig(value);
  writeSmall(value);
  const child = spawn(executable, ["build"], {cwd: root, stdio: "ignore"});
  const exited = new Promise(resolve => child.on("exit", resolve));
  await until("the output of Small", () => has("src/Small.mjs", `value = ${value};`));
  writeConfig(...saved);
  assert.equal(await exited, 0);
  build();
  noOp("After a configuration was saved during a build");
}
await configureWhileCompiled(41, "commonjs");
compiledAs("exports.value", "during a build");
await configureWhileCompiled(42, "esmodule");
compiledAs("export {", "during a build");
// What only the package itself is compiled with.
assert.ok(has("src/Small.mjs", "Generated by ReScript"));
await configureWhileCompiled(43, "esmodule", {"compiler-flags": ["-bs-no-version-header"]});
assert.ok(!has("src/Small.mjs", "Generated by ReScript"), "A flag saved during a build was not used");
writeConfig("esmodule");
build();
console.log("- ok: the configuration");

// `Use` has its call to `Lib.twice` inlined, and its source map points into
// `Lib`. A `Lib` saved once `Use` is written, while `Big` still compiles, moves
// the lines the map gives.
const writeLib = lines => fs.writeFileSync(at("src/Lib.res"),
  `${flags}${"\n".repeat(lines)}external f: int => int = "ff"\nlet twice = a => f(a) + a\n`);
const writeUse = value => fs.writeFileSync(at("src/Use.res"), `${flags}let used = Lib.twice(${value})\n`);
async function moveLinesWhileCompiled() {
  for (let tries = 1; tries <= 20; tries++) {
    writeLib(0);
    writeUse(60 + tries);
    writeBig(60 + tries);
    const child = spawn(executable, ["build"], {cwd: root, stdio: "ignore"});
    const exited = new Promise(resolve => child.on("exit", resolve));
    await until("the output of Use", () => has("src/Use.mjs", `ff(${60 + tries})`));
    writeLib(tries);
    const running = child.exitCode === null;
    assert.equal(await exited, 0);
    build();
    const map = read("src/Use.mjs.map");
    noOp("After a file that a source map points at was saved during a build");
    fs.rmSync(at("src/Use.mjs"));
    build();
    assert.equal(map, read("src/Use.mjs.map"), "A source map kept the lines of a file saved during the build");
    if (running) return;
  }
  throw new Error("No save came while Big was compiled");
}
await moveLinesWhileCompiled();
fs.rmSync(at("src/Use.res"));
fs.rmSync(at("src/Lib.res"));
build();
console.log("- ok: a file that a source map points at");

const log = fs.openSync(at("watch.log"), "w");
const watcher = spawn(executable, ["watch"], {cwd: root, stdio: ["ignore", log, log]});
const stopped = new Promise(resolve => watcher.on("exit", resolve));
try {
  // It watches the sources by then.
  await until("the first build of the watcher", () => has("watch.log", "Finished"));
  await saveWhileCompiled(2, () => async (_, last) =>
    until("the watcher's output of the text saved last", () => has("src/Big.mjs", `value = ${last};`)));
} finally {
  watcher.kill("SIGINT");
  await stopped;
}
console.log("- ok: a watcher");

// The same for every kind of input. What such a save leaves is a file older
// than the output and other than the one that was read; so is a file that an
// older one replaced.
fs.rmSync(at("src/Big.res"));
writeLib(0);
writeUse(3);
fs.writeFileSync(at("src/Typed.res"), "let a = 1\nlet b = 2\n");
fs.writeFileSync(at("src/Typed.resi"), "let a: int\nlet b: int\n");
build();
noOp("After an ordinary build");
function saveBefore(output, age, file, text) {
  const before = (time(output) - age) / 1000;
  fs.writeFileSync(at(file), text);
  fs.utimesSync(at(file), before, before);
}
for (const [what, age] of [["just before the output", 0.5], ["long before it", 5e8]]) {
  const value = age < 1 ? 51 : 52;
  saveBefore("src/Small.mjs", age, "src/Small.res", `let value = ${value}\n`);
  build();
  assert.ok(has("src/Small.mjs", `value = ${value};`), `A source of ${what} was not compiled`);
  noOp(`A source of ${what}`);

  const map = read("src/Use.mjs.map");
  saveBefore("src/Use.mjs", age, "src/Lib.res", `${flags}${"\n".repeat(value)}external f: int => int = "ff"\nlet twice = a => f(a) + a\n`);
  build();
  assert.notEqual(read("src/Use.mjs.map"), map, `A source map kept the lines of a file of ${what}`);
  noOp(`A file that a source map points at, of ${what}`);

  const exported = age < 1 ? "let a: int\n" : "let b: int\n";
  saveBefore("src/Typed.mjs", age, "src/Typed.resi", exported);
  build();
  assert.ok(!has("src/Typed.mjs", age < 1 ? "  b," : "  a,"), `An interface of ${what} was not read`);
  noOp(`An interface of ${what}`);

  const compiled = age < 1 ? "commonjs" : "esmodule";
  writeConfig(compiled);
  saveBefore("src/Small.mjs", age, "rescript.json", read("rescript.json"));
  build();
  compiledAs(age < 1 ? "exports.value" : "export {", what);
  noOp(`A configuration of ${what}`);
}
fs.rmSync(at("src/Small.mjs"));
build();
compiledAs("export {", "before an output was removed");
console.log("- ok: every kind of input");
JS

node "$root/test.mjs" "$root" || { error "A saved file was not compiled again"; exit 1; }
success "A file saved while it is compiled, or replaced by an older one, is compiled again"
