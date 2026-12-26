// @ts-check

// Runs functions with two copies of a function that assigns a variable. In the
// OCaml compiler the second copy assigns the variable of the first
// (lam_bounded_vars.ml:176), so the values are the test.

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
assert.doesNotMatch(await readFile(file, "utf8"), /Counter\./);
const main = await import(pathToFileURL(file).href);

assert.equal(main.once(10), 14);
assert.deepEqual(main.twice(10, 20), [14, 25]);
assert.deepEqual(main.inCallback(10, [1, 2]), [17, 18]);
assert.deepEqual(main.loops(8, 1000), [3, 9]);
