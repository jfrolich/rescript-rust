#!/bin/bash
set -e
cd "$(dirname "$0")"
source "../utils.sh"
bold "Test: A warning at another file's external follows an edit of that file"
node --input-type=module <<'JS'
import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import {spawn, spawnSync} from "node:child_process";

const root = fs.realpathSync(fs.mkdtempSync(path.join(os.tmpdir(), "rescript-warning-place-")));
let lib = path.join(root, "src/Lib.res");
const external = 'external eq: (\'a, \'a) => bool = "%equal"\n';
function build() {
  const result = spawnSync(process.env.REWATCH_EXECUTABLE, ["build"], {
    cwd: root, encoding: "utf8", timeout: 20000,
  });
  assert.ifError(result.error);
  assert.equal(result.status, 0, result.stdout + result.stderr);
  return result.stdout + result.stderr;
}
// The report without colors; none while a build under watch replaces it.
function log() {
  const file = path.join(root, "lib/rescript/.compiler.log");
  let text = "";
  try {
    text = fs.readFileSync(file, "utf8");
  } catch (error) {
    if (error.code !== "ENOENT") throw error;
  }
  return text
    .replace(/\x1b\[[0-9;]*m/g, "")
    .split("\n").filter(line => !line.startsWith("#")).join("\n");
}
function reports(line) {
  return log().includes(`Lib.res:${line}:1-40`) && (log().match(/Warning number 102/g) ?? []).length === 1;
}
async function until(condition, what) {
  for (let waited = 0; !condition(); waited += 100) {
    assert.ok(waited < 30000, `${what}\n${log()}`);
    await new Promise(resolve => setTimeout(resolve, 100));
  }
}
let watcher;
try {
  fs.mkdirSync(path.join(root, "src"));
  fs.writeFileSync(path.join(root, "rescript.json"), JSON.stringify({
    name: "warning-place", sources: {dir: "src", subdirs: true}, warnings: {number: "+102", error: "-a"},
  }));
  fs.writeFileSync(lib, `\n\n${external}`);
  fs.writeFileSync(path.join(root, "src/User.res"), "module M: {let eq: ('a, 'a) => bool} = Lib\n");
  fs.writeFileSync(path.join(root, "src/Other.res"), "let x = 1\n");
  build();
  assert.ok(reports(3), log());
  build();
  assert.ok(reports(3), "a build without a change\n" + log());

  fs.writeFileSync(lib, `// one\n// two\n\n\n${external}`);
  build();
  const incremental = log();
  assert.ok(reports(5), "an edit above the external\n" + incremental);
  assert.match(build(), /up to date|Compiled 0 modules/);
  assert.equal(log(), incremental, "a build without a change after it");
  spawnSync(process.env.REWATCH_EXECUTABLE, ["clean"], {cwd: root, timeout: 20000});
  build();
  assert.equal(log(), incremental, "a clean build");

  // The retry with locations records the move too.
  fs.mkdirSync(path.join(root, "src/sub"));
  const moved = path.join(root, "src/sub/Lib.res");
  fs.renameSync(lib, moved);
  lib = moved;
  build();
  assert.ok(log().includes("src/sub/Lib.res:5:1-40"), "the external's file is moved\n" + log());
  assert.match(build(), /up to date|Compiled 0 modules/, "a build without a change after a move");

  watcher = spawn(process.env.REWATCH_EXECUTABLE, ["watch"], {cwd: root, stdio: "ignore"});
  fs.writeFileSync(path.join(root, "src/Other.res"), "let x = 2\n");
  await until(() => fs.existsSync(path.join(root, "lib/rescript/watch.lock")), "the watcher starts");
  // Edits until the watcher takes one: it may still be starting.
  let lines = 5;
  await until(() => {
    if (lines < 300) {
      lines += 1;
      fs.writeFileSync(lib, `${"\n".repeat(lines - 1)}${external}`);
    }
    return /Lib\.res:([6-9]|\d\d+):1-40/.test(log());
  }, "an edit under watch");
  const last = lines;
  await until(() => reports(last), "the last edit under watch");
} finally {
  // It writes in the project until it is gone.
  if (watcher && watcher.exitCode === null && watcher.signalCode === null) {
    const gone = new Promise(resolve => watcher.once("exit", resolve));
    watcher.kill("SIGINT");
    await gone;
  }
  fs.rmSync(root, {recursive: true, force: true, maxRetries: 10, retryDelay: 100});
}
JS
success "The place of the warning is that of the external"
