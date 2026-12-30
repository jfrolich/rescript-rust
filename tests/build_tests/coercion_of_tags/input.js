// @ts-check

// Coercions of polymorphic variants where the answer is not OCaml's
// (compiler-rust/docs/CHECKER_DEPARTURES.md, Y), so they are no fixtures.

import * as assert from "node:assert/strict";
import * as fs from "node:fs/promises";
import * as path from "node:path";
import { pathToFileURL } from "node:url";
import { stripVTControlCharacters } from "node:util";
import { setup } from "#dev/process";

const { execBuild, execBuildOrThrow, execClean } = setup(import.meta.dirname);

/** @param {string} unit */
const run = unit => {
  const dir = path.join(import.meta.dirname, "lib", "es6", "src");
  return import(pathToFileURL(path.join(dir, `${unit}.mjs`)).href);
};

await execClean();
await execBuildOrThrow();
const { results: coerced } = await run("Coerced");
assert.deepEqual(coerced, ["A", "A", "Second", "First"]);
const { results: numbers } = await run("Numbers");
assert.deepEqual(numbers, [
  "3",
  "Two",
  "num 2",
  "num 2",
  "text a",
  "one",
  "text 1.5",
  "num 2",
]);
const { results: payloads } = await run("Payloads");
assert.deepEqual(payloads, ["text Obj", "any", "any", "none", "text A"]);

// A coercion that would give a value no case matches, or one of the wrong type.
const refused = {
  "a number to the text of `@as`": `
type target = | @as("1") One | @as("2") Two
let f = (x: [#1 | #2]) => (x :> target)`,
  "a number to the number of `@as`": `
type target = | @as(1) One | @as(2) Two
let f = (x: [#1 | #2]) => (x :> target)`,
  "a number to the text of an unboxed variant": `
@unboxed type target = Text(string)
let f = (x: [#1 | #2]) => (x :> target)`,
  "a number to a text beside another number": `
@unboxed type target = | @as(1) One | Text(string)
let f = (x: [#1 | #2]) => (x :> target)`,
  "a number to a number in a tagged variant": `
type target = | @as("1") One | Num(int)
let f = (x: [#1]) => (x :> target)`,
  "a number where no case has its text": `
@unboxed type target = Num(int) | Flag(bool)
let f = (x: [#1 | #2]) => (x :> target)`,
  "a text to a constructor with a payload": `
type target = P(int) | Q(string)
let f = (x: [#P]) => (x :> target)`,
  "a text to the `@as` of a constructor with a payload": `
type target = | A | @as("P") Other({"y": int})
let f = (x: [#P]) => (x :> target)`,
  "a text to an inline record": `
@unboxed type target = Obj({y: int})
let f = (x: [#Obj]) => (x :> target)`,
  "a text to an unboxed function": `
@unboxed type target = | @as("Fn") Call(int => int)
let f = (x: [#Fn]) => (x :> target)`,
  "one text of two to a constructor with a payload": `
type target = A | B(int)
let f = (x: [#A | #B]) => (x :> target)`,
  "a text to an abstract payload": `
module M: {type t} = {type t = string}
@unboxed type target = | @as("A") Own(M.t)
let f = (x: [#A]) => (x :> target)`,
  "a number to an abstract payload": `
module M: {type t} = {type t = string}
@unboxed type target = | @as("1") One | Own(M.t)
let f = (x: [#1]) => (x :> target)`,
  "a number to a private payload": `
module M: {type t = private int} = {type t = int}
@unboxed type target = | @as("1") One | Own(M.t)
let f = (x: [#1]) => (x :> target)`,
  "a tag with a payload": `
type target = A(int)
let f = (x: [#A(int)]) => (x :> target)`,
  "a tag another file requires to a constructor with a payload": `
type target = A(int) | B(string)
let f = (x: Tags.held<_>) => (x.value :> target)`,
  "a number to a string": "let f = (x: [#1 | #2]) => (x :> string)",
  "a tag that is only possible": "let f = (x: Tags.maybe<_>) => (x.value :> string)",
};
const file = path.join(import.meta.dirname, "src", "Refused.res");
try {
  for (const [name, text] of Object.entries(refused)) {
    await fs.writeFile(file, `${text.trim()}\n`);
    const { status, stdout, stderr } = await execBuild();
    assert.notEqual(status, 0, name);
    const output = stripVTControlCharacters(stdout + stderr);
    assert.match(output, /Refused\.res/, name);
    assert.match(output, /is not a subtype of/, name);
  }
} finally {
  await fs.rm(file, { force: true });
}
await execClean();
