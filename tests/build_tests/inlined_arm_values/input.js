// @ts-check

// Runs functions that hold several copies of a `switch` from another module
// against the same functions that call it. Two arms share a body, and a copy
// that takes the body of another copy is wrong for few arguments only: 1 call
// in 540 here before copies had handlers of their own. So the external
// functions answer by their argument, by how many calls came before and by a
// seed, and the calls they get are compared with the results.
//
// Not here yet: a build with `RESCRIPT_BACKEND=check`, as in
// `inlined_shared_arms`. The new lowering prints two cases of one `switch` in
// `Inlined.res` in another order. Add the step when that is settled.

import * as assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import * as path from "node:path";
import { pathToFileURL } from "node:url";
import { setup } from "#dev/process";

const { execBuildOrThrow, execClean } = setup(import.meta.dirname);

await execClean();
await execBuildOrThrow();

const output = path.join(import.meta.dirname, "lib", "es6", "src");
const load = name => import(pathToFileURL(path.join(output, `${name}.mjs`)).href);
const inlined = await load("Inlined");
const called = await load("Called");
assert.match(await readFile(path.join(output, "Called.mjs"), "utf8"), /ArmsCalled\.f0\(/);
assert.doesNotMatch(await readFile(path.join(output, "Inlined.mjs"), "utf8"), /Arms\.f0\(/);

const b = n => ({ TAG: "B", _0: n });
const c = (n, m) => ({ TAG: "C", _0: n, _1: m });
const e = s => ({ TAG: "E", _0: s });
const shapes = ["A", "D", b(0), b(3), b(60), c(1, 4), c(4, 1), c(4, 4), e("s")];

let seed = 0;
let calls = [];
globalThis.same = x => x;
globalThis.bump = () => {
  calls.push("bump");
};
globalThis.ext = x => {
  let hash = Math.imul(seed + calls.length * 40503, 2654435761);
  for (const char of JSON.stringify(x) ?? "function") {
    hash = (Math.imul(hash, 33) + char.charCodeAt(0)) | 0;
  }
  calls.push(x);
  return ((hash ^ (hash >>> 15)) >>> 3) % 5;
};
const run = (f, p, q) => {
  calls = [];
  const result = f(p, q, "A", 1);
  return [result, calls];
};

for (const name of ["n0", "n1", "n2"]) {
  for (const p of shapes) {
    for (const q of shapes) {
      for (seed = 0; seed < 60; seed++) {
        assert.deepEqual(
          run(inlined[name], p, q),
          run(called[name], p, q),
          `${name}(${JSON.stringify([p, q])}), seed ${seed}`,
        );
      }
    }
  }
}
