// @ts-check

// Files that name `Low` only in the `-open` of their own `@@config`. `Low`
// comes last of a chain, so a build that misses the dependency starts these
// files before it and stops with "The module or file Low can't be found".

import * as assert from "node:assert/strict";
import * as fs from "node:fs/promises";
import * as path from "node:path";
import { stripVTControlCharacters } from "node:util";
import { setup } from "#dev/process";

const { execBuild, execBuildOrThrow, execClean } = setup(import.meta.dirname);

const src = path.join(import.meta.dirname, "src");
const low = path.join(src, "Low.res");
const renamed = path.join(src, "Renamed.res");
const before = await fs.readFile(low, "utf8");

const refused = async () => {
  const { status, stdout, stderr } = await execBuild();
  assert.notEqual(status, 0);
  return stripVTControlCharacters(stdout + stderr);
};

try {
  await execClean();
  await execBuildOrThrow();

  // A change of `Low` reaches them.
  await fs.writeFile(low, before.replace("let one", "let uno = 1\nlet once"));
  assert.match(await refused(), /value one can't be found/);

  // So does its removal, and its return.
  await fs.rename(low, renamed);
  assert.match(await refused(), /module or file Low can't be found/);
  await fs.rename(renamed, low);
  await fs.writeFile(low, before);
  await execBuildOrThrow();

  // A way back to a file that opens it is a cycle.
  await fs.writeFile(low, `${before}let back = Whole.x\n`);
  const cycle = await refused();
  assert.match(cycle, /circular dependency/i);
  assert.match(cycle, /Whole/);
} finally {
  await fs.rm(renamed, { force: true });
  await fs.writeFile(low, before);
  await execClean();
}
