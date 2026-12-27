#!/bin/bash
set -e
cd "$(dirname "$0")"
source "../utils.sh"
bold "Test: The user of a dynamic import waits for what the imported unit's JavaScript tells"
node --input-type=module <<'JS'
import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import {spawnSync} from "node:child_process";

const root = fs.mkdtempSync(path.join(os.tmpdir(), "rescript-dynamic-import-order-"));
const src = path.join(root, "src");
const write = (name, text) => fs.writeFileSync(path.join(src, name), text);
const read = name => fs.readFileSync(path.join(src, name), "utf8");
function build(threads) {
  const result = spawnSync(process.env.REWATCH_EXECUTABLE, ["build"], {
    cwd: root, encoding: "utf8", timeout: 60000,
    env: {...process.env, RAYON_NUM_THREADS: String(threads)},
  });
  assert.ifError(result.error);
  // A build tries again after a panic, and can end well.
  assert.doesNotMatch(result.stderr, /panicked/);
  return result;
}
function builds(threads) {
  const result = build(threads);
  assert.equal(result.status, 0, result.stdout + result.stderr);
}
const pure = /\/\* No side effect \*\/\s*$/;
const impure = /\/\* Target Not a pure module \*\/\s*$/;

// `Target` publishes its signature first. Its body then takes long to compile,
// and whoever does not wait takes it for a module with an effect.
const body = "let x = 12\nlet g = (a, b) => a + b\n" + Array.from({length: 600}, (_, i) =>
  `let f${i} = (a, b) =>\n  switch (a, b) {\n  | (Some(x), Some(y)) => x + y + ${i}\n` +
  `  | (Some(x), None) => x\n  | (None, _) => ${i}\n  }\n`).join("");
const uses = {
  Await: "let foo = async z => {\n  module U = await Target\n  U.g(U.x, z)\n}\n",
  Alias: "module T = Target\nlet foo = async z => {\n  module U = await T\n  U.g(U.x, z)\n}\n",
  Value: "let foo = () => import(Target.x)\n",
  Unit: "module type S = module type of Target\nlet foo = () => import(module(Target: S))\n",
  // `LongerName.load` is inlined here: `Target` is named by its body only.
  Inlined: "let foo = () => LongerName.load()\n",
  Static: "let foo = z => Target.g(Target.x, z)\n",
};
const files = Object.keys(uses).flatMap(use => Array.from({length: 5}, (_, i) => `${use}${i}`));
try {
  fs.mkdirSync(src);
  fs.writeFileSync(path.join(root, "rescript.json"), JSON.stringify({
    name: "dynamic-import-order", sources: "src",
    "package-specs": {module: "esmodule", "in-source": true}, suffix: ".mjs",
    "compiler-flags": ["-bs-cross-module-opt"], warnings: {number: "-a"},
  }));
  write("Target.resi", "let x: int\nlet g: (int, int) => int\n");
  write("Target.res", body);
  write("LongerName.res", "let load = () => import(Target.x)\n");
  for (const file of files) {
    write(`${file}.res`, `${uses[file.slice(0, -1)]}let k = 3\n`);
    write(`Of${file}.res`, `let _ = ${file}.k\nlet y = 1\n`);
  }
  for (const threads of [10, 10, 10, 1]) {
    spawnSync(process.env.REWATCH_EXECUTABLE, ["clean"], {cwd: root, timeout: 60000});
    builds(threads);
    for (const file of files) {
      assert.match(read(`${file}.mjs`), pure, `${file} with ${threads} workers`);
      assert.doesNotMatch(read(`Of${file}.mjs`), /import/, `Of${file} with ${threads} workers`);
    }
  }

  // An effect in `Target` reaches its users, also where another module that
  // has an effect of its own stands between.
  write("LongerName.res", "let load = () => import(Target.x)\nlet () = Console.log(\"load\")\n");
  builds(10);
  write("Target.res", `${body}let () = Console.log("target")\n`);
  builds(10);
  for (const file of files) assert.match(read(`${file}.mjs`), impure, `${file} after the edit`);

  // A `Target` that does not compile: its users are not reported, and are
  // compiled again when it does.
  write("Target.res", `${body}let wrong: string = 1\n`);
  for (const file of files) write(`${file}.res`, `${uses[file.slice(0, -1)]}let k = 4\n`);
  const refused = build(10);
  assert.notEqual(refused.status, 0);
  assert.doesNotMatch(refused.stdout + refused.stderr, /Await|Inlined|Static/);
  write("Target.res", body);
  write("LongerName.res", "let load = () => import(Target.x)\n");
  builds(10);
  for (const file of files) assert.match(read(`${file}.mjs`), pure, `${file} after the repair`);

  // `Target` and `User` compile in one round. `User` names `Between`, which the
  // round before compiled, and only the body it inlines names `Target`.
  write("Flag.res", "let flag = true\n");
  write("Target.res", `${body}let u = Flag.flag ? 1 : 2\n`);
  write("Between.res", "let load = z => Target.g(Target.x, z)\n");
  write("User.res", "let foo = () => Between.load(3)\n");
  builds(10);
  assert.match(read("User.mjs"), /return Target\.x \+ 3 \| 0;/);
  write("Flag.res", "let flag = false\n");
  write("Between.res", "let load = z => Target.g(z, Target.x)\n");
  builds(10);
  assert.match(read("User.mjs"), /return 3 \+ Target\.x \| 0;/);
  assert.match(read("User.mjs"), pure);
} finally {
  fs.rmSync(root, {recursive: true});
}
JS
success "Dynamic imports wait for their units"
