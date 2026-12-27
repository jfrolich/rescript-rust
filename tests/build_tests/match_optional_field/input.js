// @ts-check

// Runs a match that writes an optional field both as `a: A` and as `a: ?Some(A)`.
// The OCaml compiler takes the two for disjoint (parmatch.ml:1841) and stops with
// `Not_found`, so there is no reference and the values are the test.

import * as assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import * as path from "node:path";
import { pathToFileURL } from "node:url";
import { setup } from "#dev/process";

const { execBuildOrThrow, execClean } = setup(import.meta.dirname);

await execClean();
await execBuildOrThrow();

const file = path.join(import.meta.dirname, "lib", "es6", "src", "Main.mjs");
assert.doesNotMatch(await readFile(file, "utf8"), /throw undefined/);
const main = await import(pathToFileURL(file).href);

const records = [undefined, "A", "B"].flatMap(a =>
  ["A", "B"].map(c => (a === undefined ? { c } : { a, c })),
);
for (const x of records) {
  for (const y of records) {
    for (const k of [true, false]) {
      const some = y.a !== undefined;
      const expected =
        y.c === "A" && y.a === "A"
          ? 0
          : x.c === "A"
            ? 1
            : some && k
              ? 2
              : some && x.a === "B"
                ? 3
                : 9;
      const input = JSON.stringify([x, y, k]);
      assert.equal(main.closed([x, y], k), expected, input);
      if (expected === 9) {
        assert.throws(
          () => main.partial([x, y], k),
          error => error?.RE_EXN_ID === "Match_failure",
          input,
        );
      } else {
        assert.equal(main.partial([x, y], k), expected, input);
      }
    }
  }
}

// The new lowering prints the same.
await execClean();
await execBuildOrThrow([], {
  env: { ...process.env, RESCRIPT_BACKEND: "check" },
});
