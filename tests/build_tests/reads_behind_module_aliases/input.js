// @ts-check

// Units that reach a module of `Low` through aliases of other units: a change
// of `Low` must check them again, although the units between do not change.

import * as assert from "node:assert/strict";
import * as fs from "node:fs/promises";
import * as path from "node:path";
import { setup } from "#dev/process";

const { execBuild, execBuildOrThrow, execClean } = setup(import.meta.dirname);

const low = path.join(import.meta.dirname, "src", "Low.res");
const before = await fs.readFile(low, "utf8");
const calls = [
  "Included",
  "Named",
  "NamedInOpen",
  "Applied",
  "Nested",
  "NestedInOpen",
];
/** @param {string} unit */
const js = unit =>
  fs.readFile(
    path.join(import.meta.dirname, "lib", "es6", "src", `${unit}.mjs`),
    "utf8",
  );
const coerced = path.join(import.meta.dirname, "src", "Coerced.res");
const coercedText = await fs.readFile(coerced, "utf8");

try {
  await execClean();
  await execBuildOrThrow();
  for (const unit of calls) {
    assert.match(await js(unit), /\.f\(1, 2\)/, unit);
  }

  // The order of the arguments is that of the declaration.
  await fs.writeFile(low, before.replace("(~a, ~b)", "(~b, ~a)"));
  const refused = await execBuild();
  assert.notEqual(refused.status, 0, "the coercion no longer fits");
  assert.match(refused.stdout + refused.stderr, /Coerced\.res/);

  await fs.writeFile(
    coerced,
    coercedText.replace("(~a: int, ~b: int)", "(~b: int, ~a: int)"),
  );
  await execBuildOrThrow();
  for (const unit of calls) {
    assert.match(await js(unit), /\.f\(2, 1\)/, unit);
  }

  // A new item shadows what a file that opens `Low` by its flags uses.
  const swapped = await fs.readFile(low, "utf8");
  await fs.writeFile(low, `${swapped}let ignore = 5\n`);
  const shadowed = await execBuild();
  assert.notEqual(shadowed.status, 0, "`ignore` is no function");
  assert.match(shadowed.stdout + shadowed.stderr, /OwnOpen\.res/);

  // So does one in a module that a second open finds through the first.
  await fs.writeFile(low, swapped);
  await execBuildOrThrow();
  await fs.writeFile(
    low,
    swapped.replace("module M = {", "module M = {\n  let ignore = 5"),
  );
  const nested = await execBuild();
  assert.notEqual(nested.status, 0, "`ignore` is no function");
  assert.match(nested.stdout + nested.stderr, /OwnOpens\.res/);
} finally {
  await fs.writeFile(low, before);
  await fs.writeFile(coerced, coercedText);
}
await execClean();
