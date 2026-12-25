// @ts-check

// Runs values that several patterns take apart. The OCaml compiler stops on
// these programs, so the values are the test.

import * as assert from "node:assert/strict";
import * as path from "node:path";
import { pathToFileURL } from "node:url";
import { setup } from "#dev/process";

const { execBuildOrThrow, execClean } = setup(import.meta.dirname);

await execClean();
await execBuildOrThrow();

const file = path.join(import.meta.dirname, "lib", "es6", "src", "Main.mjs");
const main = await import(pathToFileURL(file).href);

for (const [name, expected] of [
  ["tuple", [1, 2, 3]],
  ["record", [1, 2, 3]],
  ["effects", [1, 2, 3]],
  ["notWritten", [1, 2, 5]],
  ["recursive", [1, 2, 3]],
]) {
  main.calls.length = 0;
  assert.deepEqual(main[name](), expected, name);
  assert.deepEqual(main.calls, name === "effects" ? [1, 2, 3] : [1], name);
}
