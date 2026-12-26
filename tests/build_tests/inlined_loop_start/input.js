// @ts-check

// Runs loops of functions inlined from another module. The OCaml compiler can
// start one at another argument (lam_bounded_vars.ml:108), so the values are
// the test.

import * as assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import * as path from "node:path";
import { pathToFileURL } from "node:url";
import { setup } from "#dev/process";

const { execBuildOrThrow, execClean } = setup(import.meta.dirname);

await execClean();
await execBuildOrThrow();

const file = path.join(import.meta.dirname, "lib", "es6", "src", "Main.mjs");
// The functions are inlined; a call would not test the copies.
assert.doesNotMatch(await readFile(file, "utf8"), /Loops\./);
const main = await import(pathToFileURL(file).href);

const seen = f => {
  const values = [];
  f(x => {
    values.push(x);
  });
  return values;
};
assert.deepEqual(seen(k => main.from(k, 5)), [5, 5, 6]);
assert.deepEqual(seen(k => main.fromSecond(k, 5)), [5, 5, 6]);
assert.deepEqual(seen(k => main.fromLocal(x => x + 4, k)), [5, 5, 6]);
assert.deepEqual(seen(k => main.downTo(k, 3, 5)), [3, 5, 4, 3]);
assert.deepEqual(seen(k => main.downToSwapped(3, 5, k)), [3, 5, 4, 3]);
assert.deepEqual(seen(k => main.computed(k, 3, 5)), [4, 5]);
assert.deepEqual(seen(k => main.computedSwapped(3, 5, k)), [4, 5]);

// The new lowering prints the same.
await execClean();
await execBuildOrThrow([], {
  env: { ...process.env, RESCRIPT_BACKEND: "check" },
});
