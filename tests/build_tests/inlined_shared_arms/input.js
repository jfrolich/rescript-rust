// @ts-check

// Runs functions whose copies share the label of an arm. The OCaml compiler
// gives one copy the arm of another, or stops, so the values are the test.

import * as assert from "node:assert/strict";
import * as path from "node:path";
import { pathToFileURL } from "node:url";
import { setup } from "#dev/process";

const { execBuildOrThrow, execClean } = setup(import.meta.dirname);

await execClean();
await execBuildOrThrow();

const file = path.join(import.meta.dirname, "lib", "es6", "src", "Main.mjs");
const main = await import(pathToFileURL(file).href);

const none = undefined;
const b = n => ({ TAG: "B", _0: n });

assert.deepEqual(main.smallFirst(1, none, 5, none), [0, 4330]);
assert.deepEqual(main.smallFirst(none, 1, none, 5), [0, 4330]);
assert.deepEqual(main.smallFirst(1, 1, 5, none), [7, 4330]);
assert.deepEqual(main.largeFirst(5, none, 1, none), [4330, 0]);
assert.deepEqual(main.largeFirst(5, none, 1, 1), [4330, 7]);

// nested(p, q, r, s): apply(q, s) calls apply(p, r) when neither is `D`.
assert.equal(main.nested(b(3), b(5), "A", "A"), 10);
assert.equal(main.nested("A", b(5), b(3), "A"), 10);
assert.equal(main.nested("D", b(5), b(3), "A"), 5);
assert.equal(main.nested(b(3), b(5), "A", "D"), 6);
assert.equal(main.nested("A", "A", "A", "A"), 100);

// 10 * 20 + 30 * 40 + 1000: the arm of the inner copy.
assert.equal(main.direct(1, none), 2400);
assert.equal(main.direct(none, 1), 2400);
assert.equal(main.direct(1, 1), 7);
assert.equal(main.directValue(1, none), 2410);

// last(p, on): the large arm for `p` twice, the first case, the arm for `p + 1`.
assert.deepEqual(main.last(1, false), [650, 650, 3, 1310]);
assert.deepEqual(main.last(1, true), [650, 650, 3, 1310]);

// The new lowering prints the same.
await execClean();
await execBuildOrThrow([], {
  env: { ...process.env, RESCRIPT_BACKEND: "check" },
});
