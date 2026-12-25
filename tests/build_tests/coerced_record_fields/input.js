// @ts-check

// Runs reads and writes of a record through a type it was coerced to, which has
// the fields in another order. The OCaml compiler takes the field at the
// position in that type, so its output is wrong: the values are the test.

import * as assert from "node:assert/strict";
import * as path from "node:path";
import { pathToFileURL } from "node:url";
import { setup } from "#dev/process";

const { execBuildOrThrow, execClean } = setup(import.meta.dirname);

await execClean();
await execBuildOrThrow();

Object.assign(globalThis, { log: () => undefined });
const file = path.join(import.meta.dirname, "lib", "es6", "src", "Main.mjs");
const main = await import(pathToFileURL(file).href);

for (const name of [
  "literal",
  "local",
  "called",
  "constant",
  "pattern",
  "runtimeNames",
  "read",
  "largeLocal",
  "largeLiteral",
  "inline",
  "inlineLiteral",
  "inlineConstant",
  "inlineExported",
  "inlineInOtherUnit",
  "inlineBound",
]) {
  assert.equal(main[name](10, 20), 20, name);
}
assert.deepEqual(main.named(), [10, 20]);
assert.equal(main.written(10, 20), 1220);
assert.equal(main.inlineWritten(10, 20), 1120);
assert.deepEqual(main.largeMissing(10, 20), [undefined, undefined]);
assert.equal(main.largeRead(10, 20), 31);
assert.equal(main.largeWritten(10, 20), 31);
assert.equal(main.callSmallF(3), 3);
assert.equal(main.callSmallG(3, 4), 7);
assert.equal(main.callLargeF(3), 3);
assert.equal(main.callLargeG(3, 4), 7);

await execClean();
