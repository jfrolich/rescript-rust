// @ts-check

// Runs a function that the output holds twice, with a recursive group in it.
// The OCaml compiler lets the second one read a variable of the first, which is
// not in scope: there is no output to compare with, and the values are the
// test.
//
//   RESCRIPT_JS_PRINTER=oxc node input.js     the same for the opt-in printer

import * as assert from "node:assert/strict";
import * as fs from "node:fs";
import * as path from "node:path";
import { pathToFileURL } from "node:url";
import { setup } from "#dev/process";

const { execBuildOrThrow, execClean } = setup(import.meta.dirname);

await execClean();
await execBuildOrThrow();

const file = path.join(import.meta.dirname, "lib", "es6", "src", "Main.mjs");
const main = await import(pathToFileURL(file).href);

assert.equal(main.call("s", 1), 4);
assert.equal(main.called("u", 1), 4);
// Else this tests nothing.
const copies = fs.readFileSync(file, "utf8").split("let f = ").length - 1;
assert.ok(copies > 2, `${copies} functions`);

await execClean();
