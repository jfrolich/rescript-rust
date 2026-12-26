#!/bin/bash
set -e
cd "$(dirname "$0")"
source "../utils.sh"
bold "Test: A source map follows an edit of another file it points into"
node --input-type=module <<'JS'
import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import {spawn, spawnSync} from "node:child_process";

const root = fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), "rescript-inlined-map-")));
const lib = path.join(root, "src/Lib.res");
const flags = '@@config({flags: ["-bs-cross-module-opt"]})\n';
const values = 'external f: int => int = "ff"\nlet minus = (a: int, b: int) => b - a\n';
// `lines` empty lines above what the other modules inline.
const writeLib = lines => fs.writeFileSync(lib, flags + "\n".repeat(lines) + values);
const writeConfig = config =>
  fs.writeFileSync(path.join(root, "rescript.json"), JSON.stringify({
    name: "inlined-map", sources: ["src"], suffix: ".mjs", warnings: {number: "-a"}, ...config,
  }));
function run(...args) {
  const result = spawnSync(process.env.REWATCH_EXECUTABLE, args, {
    cwd: root, encoding: "utf8", timeout: 20000,
  });
  assert.ifError(result.error);
  assert.equal(result.status, 0, result.stdout + result.stderr);
  return result.stdout + result.stderr;
}
const unchanged = /up to date|Compiled 0 modules/;
const outputs = ["Lib", "Inl", "Twice", "Ext"];
function map(name) {
  try {
    return fs.readFileSync(path.join(root, `src/${name}.mjs.map`), "utf8");
  } catch (error) {
    if (error.code !== "ENOENT") throw error;
    return "";
  }
}
const maps = () => outputs.map(map).join("\n");
// The maps now, then those of a clean build of the same sources.
function sameAsClean(what) {
  const incremental = maps();
  run("clean");
  run("build");
  assert.equal(incremental, maps(), what);
}
async function until(condition, what) {
  for (let waited = 0; !condition(); waited += 100) {
    assert.ok(waited < 30000, what);
    await new Promise(resolve => setTimeout(resolve, 100));
  }
}
let watcher;
// It writes in the project until it is gone.
async function stop() {
  if (watcher && watcher.exitCode === null && watcher.signalCode === null) {
    const gone = new Promise(resolve => watcher.once("exit", resolve));
    watcher.kill("SIGINT");
    await gone;
  }
}
try {
  fs.mkdirSync(path.join(root, "src"));
  writeConfig({sourceMap: {enabled: "always", mode: "hidden"}});
  writeLib(1);
  fs.writeFileSync(path.join(root, "src/Inl.res"), `${flags}let use = (x, y) => Lib.minus(x, y)\n`);
  fs.writeFileSync(path.join(root, "src/Twice.res"), `${flags}let use = (x, y) => Inl.use(x, y)\n`);
  fs.writeFileSync(path.join(root, "src/Ext.res"), "include (Lib: {let f: int => int})\n");
  fs.writeFileSync(path.join(root, "src/Other.res"), "let x = 1\n");
  run("build");
  for (const name of ["Inl", "Twice", "Ext"]) {
    assert.ok(JSON.parse(map(name)).sources.includes("Lib.res"), `${name} points into Lib\n${map(name)}`);
  }
  assert.match(run("build"), unchanged, "a build without a change");

  writeLib(4);
  run("build");
  assert.match(run("build"), unchanged, "a build without a change after an edit");
  sameAsClean("an edit above the inlined code");

  // The module that points into the file is compiled again itself first.
  fs.appendFileSync(path.join(root, "src/Inl.res"), "let own = 1\n");
  run("build");
  writeLib(2);
  run("build");
  sameAsClean("an edit after one of the module that inlines");

  // Between two edited modules, one that is not edited is compiled for its
  // interface only: its map is not written, and still points into the file.
  fs.appendFileSync(path.join(root, "src/Inl.res"), "let other = Other.x\n");
  run("build");
  fs.appendFileSync(path.join(root, "src/Other.res"), "// edited\n");
  fs.appendFileSync(path.join(root, "src/Twice.res"), "// edited\n");
  run("build");
  writeLib(5);
  run("build");
  sameAsClean("an edit after a build that compiled a module for its interface only");

  // A build that writes no JavaScript leaves the maps to the next one.
  fs.appendFileSync(path.join(root, "src/Inl.res"), "let more = 1\n");
  writeLib(6);
  run("build", "--check-only");
  run("build");
  writeLib(3);
  run("build", "--check-only");
  run("build");
  sameAsClean("an edit seen first by a build that only checks");

  // The maps the last edit under watch must give.
  writeLib(400);
  run("clean");
  run("build");
  const expected = maps();
  writeLib(3);
  run("build");
  const before = maps();
  watcher = spawn(process.env.REWATCH_EXECUTABLE, ["watch"], {cwd: root, stdio: "ignore"});
  await until(() => fs.existsSync(path.join(root, "lib/rescript/watch.lock")), "the watcher starts");
  // Edits until the watcher takes one: it may still be starting.
  let lines = 3;
  await until(() => {
    if (lines < 300) writeLib(++lines);
    return map("Lib") !== "" && maps() !== before;
  }, "an edit under watch");
  writeLib(400);
  await until(() => maps() === expected, "the last edit under watch");
  await stop();

  // Without maps nothing points into the file.
  writeConfig({});
  run("build");
  writeLib(9);
  assert.match(run("build"), /Compiled 1 module/, "a project without maps");
} finally {
  await stop();
  fs.rmSync(root, {recursive: true, force: true, maxRetries: 10, retryDelay: 100});
}
JS
success "The maps are those of a clean build"
