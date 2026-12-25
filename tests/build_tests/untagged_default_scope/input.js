// @ts-check

// Runs functions whose default action is printed in two clauses of one
// `switch`. The OCaml compiler declares its variables twice in that scope, so
// its module does not load and its text cannot be the reference: the values are
// the test.

import * as assert from "node:assert/strict";
import * as path from "node:path";
import { pathToFileURL } from "node:url";
import { setup } from "#dev/process";

const { execBuildOrThrow, execClean } = setup(import.meta.dirname);

await execClean();
await execBuildOrThrow();

const file = path.join(import.meta.dirname, "lib", "es6", "src", "Main.mjs");
const main = await import(pathToFileURL(file).href);
const date = new Date();

// The default action stands in two clauses.
assert.equal(main.classify("a", () => 1), 2);
assert.equal(main.classify(1, () => "a"), 4);
assert.equal(main.classify(true, () => 1), 5);
assert.equal(main.classify([], () => []), 6);
assert.throws(
  () => main.classify(date, () => 1),
  error => /** @type {any} */ (error).RE_EXN_ID === main.IsDate,
);

// Its variables are assigned, captured and recursive.
assert.deepEqual(
  ["a", 1, []].map(x => main.count(x, 10)),
  [2, 14, 14],
);
assert.deepEqual(
  ["a", 1, []].map(x => main.sum(x, 3)),
  [2, 8, 8],
);

// Its function is called once.
assert.deepEqual(
  ["a", 1, []].map(x => main.once(x, () => 3)),
  [1, 3, 3],
);
assert.equal(main.seen.contents, 12);
assert.deepEqual(
  ["a", 1, []].map(x => main.countdown(x)),
  [1, 0, 0],
);

// The default holds the action once more.
assert.deepEqual(
  ["a", [], 1, true, date].map(x => main.deeper(x, () => 5)),
  [1, 4, 9, 9, 9],
);

// A variable that only a function reads.
main.seen.contents = 0;
assert.deepEqual(
  ["a", 1, date].map(x => main.captured(x, 5)),
  [1, 5, 5],
);
assert.equal(main.seen.contents, 26);

// The new lowering prints the same.
await execClean();
await execBuildOrThrow([], {
  env: { ...process.env, RESCRIPT_BACKEND: "check" },
});

await execClean();
