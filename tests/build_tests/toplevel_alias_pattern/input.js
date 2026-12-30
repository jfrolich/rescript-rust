// @ts-check

// A top-level `let` whose pattern can fail to match and has an alias. The OCaml compiler
// lets it through (translmod.ml:361), compiles it when the match goes away because the
// value is known, and stops with an assertion (lam_coercion.ml:206) when it stays. Where it
// stops we refuse the pattern. There is no output of OCaml's to compare with, so these are
// not among the `super_errors` fixtures.
//
// It stops in the same place on an or-pattern that cannot fail, with or without an alias.
// Those programs are valid; we cannot compile them either and say what to write instead.

import * as assert from "node:assert/strict";
import * as path from "node:path";
import { pathToFileURL } from "node:url";
import { stripVTControlCharacters } from "node:util";
import { setup } from "#dev/process";

const refused = setup(path.join(import.meta.dirname, "refused"));
const accepted = setup(path.join(import.meta.dirname, "accepted"));

const fails =
  "This pattern can fail to match, so it is not allowed in a top-level `let` binding.";
const cannotFail =
  "This pattern cannot be compiled in a top-level `let` binding. Match on the value with `switch` instead.";

/** The place of the pattern that is refused in each unit, with its alias, and the error. */
const places = {
  Constant: ["1:5-20", fails],
  External: ["2:5-20", fails],
  // The match of the first goes away, and the third stands inside of the second's.
  SecondOfTwo: ["3:5-21", fails],
  // Known, but nothing takes the match of a variant away.
  Variant: ["2:5-20", fails],
  Or: ["1:5-26", cannotFail],
  OrWithoutAlias: ["1:5-17", cannotFail],
};

for (const checker of ["old", "new"]) {
  for (const backend of ["", "check"]) {
    const env = {
      ...process.env,
      RESCRIPT_CHECKER: checker,
      RESCRIPT_BACKEND: backend,
    };
    const label = `${checker} checker, backend "${backend}"`;
    await refused.execClean();
    const { stdout, stderr } = await refused.execBuild([], { env });
    const reports = stripVTControlCharacters(stdout + stderr)
      .split("We've found a bug for you!")
      .slice(1);
    const found = reports.map(report => {
      const [, name, place] = /(\w+)\.res:(\S+)/.exec(report) ?? [];
      const text = report.replace(/\s+/g, " ");
      return [name, [place, [fails, cannotFail].find(e => text.includes(e))]];
    });
    assert.deepEqual(Object.fromEntries(found), places, label);
    assert.equal(found.length, Object.keys(places).length, label);

    await accepted.execClean();
    await accepted.execBuildOrThrow([], { env });
  }
}

const file = path.join("accepted", "lib", "es6", "src", "Main.mjs");
const main = await import(
  pathToFileURL(path.join(import.meta.dirname, file)).href
);
assert.equal(main.x, 1);
assert.deepEqual(main.record, { contents: 1 });
assert.deepEqual([main.anything, main.either, main.tag], [2, 3, "a"]);
assert.deepEqual([main.first, main.second, main.both], [4, 5, [4, 5]]);
assert.deepEqual([main.six, main.option], [6, 6]);
assert.deepEqual([main.inner, main.outer], [6, 6]);
assert.deepEqual([main.seven, main.eight, main.array], [7, 8, [7, 8]]);
assert.deepEqual(main.local(8), [8, 8]);
assert.throws(
  () => main.local(undefined),
  error => error?.RE_EXN_ID === "Match_failure",
);
assert.deepEqual([main.Inner.x, main.Inner.whole], [10, 10]);

await refused.execClean();
await accepted.execClean();
