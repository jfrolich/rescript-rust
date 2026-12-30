// @ts-check

// A parameter inside the argument of a record spread, where the answer is not OCaml's
// (compiler-rust/docs/CHECKER_DEPARTURES.md, AC-3 and AC-4), so this is no fixture.

import * as assert from "node:assert/strict";
import * as fs from "node:fs/promises";
import * as path from "node:path";
import { pathToFileURL } from "node:url";
import { stripVTControlCharacters } from "node:util";
import { setup } from "#dev/process";

const { execBuild, execBuildOrThrow, execClean } = setup(import.meta.dirname);

await execClean();
await execBuildOrThrow();
const main = path.join(import.meta.dirname, "lib", "es6", "src", "Main.mjs");
const { results } = await import(pathToFileURL(main).href);
assert.deepEqual(results, ["A", 2.5, "B", 4]);

// A value of another type, which OCaml accepts.
const refused = {
  "the argument of a function": `
let f = (v: Shapes.t<string>) => v.b
let bad: array<(float, int)> = f({b: [("", 1)]})`,
  "a function that is inferred": `
let f = (v: Shapes.t<'a>): array<('a, int)> => v.b
let bad: array<(float, int)> = f({b: [("", 1)]})`,
  "the function used at a number": `
let g = (v: Shapes.t<float>) => v.b->Array.map(((a, _)) => a +. 1.0)
let r = g({b: [("", 1)]})`,
  "a value": `let v: Shapes.t<string> = {b: [(1.5, 1)]}`,
};
const file = path.join(import.meta.dirname, "src", "Refused.res");
try {
  for (const [name, text] of Object.entries(refused)) {
    await fs.writeFile(file, `${text.trim()}\n`);
    const { status, stdout, stderr } = await execBuild();
    assert.notEqual(status, 0, name);
    const output = stripVTControlCharacters(stdout + stderr);
    assert.match(output, /Refused\.res/, name);
    assert.match(
      output,
      /string vs float|float vs string|This has type:\s+(string|float)/,
      name,
    );
  }
  // The arguments of a row's name are the spread's too.
  await fs.writeFile(
    file,
    `type w<'a> = [#A('a) | #B]
type s<'a> = {f: 'z. ([< w<'a>] as 'z) => 'a}
type t<'b> = {...s<array<'b>>}
let h = (v: t<int>) => v.f
let bad: int = h
`,
  );
  const { stdout, stderr } = await execBuild();
  assert.match(
    stripVTControlCharacters(stdout + stderr),
    /This has type:\s+t<int> => \[< w<array<int>>\] => array<int>/,
  );
} finally {
  await fs.rm(file, { force: true });
}
await execClean();
