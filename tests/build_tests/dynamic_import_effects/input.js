// @ts-check

// Runs a module that names another one with an effect twice: in a function that
// is dropped, and in `import`. The effect has to run before the module's own,
// which is what the static import is for. The parity fixture `required_modules`
// compares the text of these forms with the OCaml compiler's.
//
//   RESCRIPT_JS_PRINTER=oxc node input.js     the same for the opt-in printer

import * as assert from "node:assert/strict";
import * as path from "node:path";
import { pathToFileURL } from "node:url";
import { setup } from "#dev/process";

const { execBuildOrThrow, execClean } = setup(import.meta.dirname);

await execClean();
await execBuildOrThrow();

/** @type {string[]} */
const seen = [];
Object.assign(globalThis, {
  /** @param {string} value */
  see: value => void seen.push(value),
});

/** @param {string} name */
const load = name =>
  import(
    pathToFileURL(
      path.join(import.meta.dirname, "lib", "es6", "src", `${name}.mjs`),
    ).href
  );

const namedTwice = await load("NamedTwice");
assert.deepEqual(seen.splice(0), ["Early", "NamedTwice"]);
assert.equal(await namedTwice.load(), 2);
assert.deepEqual(seen.splice(0), []);

// Without a static use the effect waits for `load`.
const onlyDynamic = await load("OnlyDynamic");
assert.deepEqual(seen.splice(0), ["OnlyDynamic"]);
assert.equal(await onlyDynamic.load(), 2);
assert.deepEqual(seen.splice(0), ["Late"]);

const staysLazy = await load("StaysLazy");
assert.deepEqual(seen.splice(0), ["StaysLazy"]);
assert.equal(await staysLazy.load(), 2);
assert.deepEqual(seen.splice(0), ["Lazily"]);

const reExports = await load("ReExports");
assert.deepEqual(seen.splice(0), ["ReExported", "ReExports"]);
assert.equal(reExports.z, true);

await execClean();
