// @ts-check

// Runs assignments to an item of a literal. The OCaml compiler writes the
// item in place of `[x][0]`, so `[x][0] = 2` assigns `x`: there is no output
// to compare with, and the values are the test.
//
//   RESCRIPT_JS_PRINTER=oxc node input.js     the same for the opt-in printer

import * as assert from "node:assert/strict";
import * as path from "node:path";
import { pathToFileURL } from "node:url";
import { setup } from "#dev/process";

const { execBuildOrThrow, execClean } = setup(import.meta.dirname);

await execClean();
await execBuildOrThrow();

/** @type {unknown[]} */
const seen = [];
let calls = 0;
Object.assign(globalThis, {
  /** @param {unknown} value */
  see: value => void seen.push(structuredClone(value)),
  num: () => ++calls,
});

const file = path.join(import.meta.dirname, "lib", "es6", "src", "Main.mjs");
const main = await import(pathToFileURL(file).href);

for (const name of [
  "checked",
  "external_",
  "nested",
  "tuple",
  "record",
  "inlined",
]) {
  assert.equal(main[name](11), 11, name);
}
assert.deepEqual(main.unchecked(11, 12), [11, 12]);
assert.equal(main.constant(), 1);

assert.deepEqual(main.bound(11), [11, [5, 1]]);
assert.deepEqual(main.boundConstant(11), [11, 11]);
assert.deepEqual(main.boundComputed(), [5, 2]);
assert.deepEqual(seen.splice(0), [[1, 2]]);
assert.deepEqual(main.boundRead(11), [5, 1, 11]);
assert.equal(main.boundReadBefore(11), 11);
assert.deepEqual(seen.splice(0), [11, 5]);

await execClean();
