// @ts-check

// Runs matches with a record pattern that names no field on every value. The
// OCaml compiler skips such a case where an earlier one has read the record
// (matcher_record, matching.ml:1602), so the values are the test.

import * as assert from "node:assert/strict";
import * as path from "node:path";
import { pathToFileURL } from "node:url";
import { setup } from "#dev/process";

const { execBuildOrThrow, execClean } = setup(import.meta.dirname);

await execClean();
await execBuildOrThrow();

const file = path.join(import.meta.dirname, "lib", "es6", "src", "Main.mjs");
const main = await import(pathToFileURL(file).href);

const tags = ["A", "B"];
const bools = [true, false];
const records = tags.flatMap(q => tags.map(o => ({ q, o })));

for (const b of bools) {
  for (const e of records) {
    for (const k of tags) {
      const x = { b, e, k };
      const input = JSON.stringify(x);
      const first = b && e.q === "A" && e.o === "A";
      const answer = (one, two) => (first ? one : k === "A" ? two : 9);
      assert.equal(main.unguarded(x), answer(0, 1), input);
      assert.equal(main.guarded(x, true), answer(0, 1), input);
      assert.equal(main.guarded(x, false), answer(0, 9), input);
      const rest = first ? [0, undefined] : k === "A" ? [1, e] : [9, undefined];
      assert.deepEqual(main.rest(x), rest, input);
      const p = { TAG: "P", _0: e };
      const q = { TAG: "Q", i: e.q, j: e.o };
      assert.equal(main.payload([p, b, k]), answer(0, 2), input);
      assert.equal(main.payload([q, b, k]), answer(1, 3), input);
      assert.equal(main.payload(["N", b, k]), 9, input);
      assert.equal(main.either([e, b, k]), answer(0, 1), input);
    }
  }
}
for (const x of tags) {
  assert.equal(main.absent({ x }, true), 0);
  assert.equal(main.absent({ x }, false), 9);
  for (const y of records) {
    assert.equal(main.absent({ x, y }, true), 0);
    assert.equal(main.absent({ x, y }, false), 1);
  }
}

// The new lowering prints the same.
await execClean();
await execBuildOrThrow([], {
  env: { ...process.env, RESCRIPT_BACKEND: "check" },
});
