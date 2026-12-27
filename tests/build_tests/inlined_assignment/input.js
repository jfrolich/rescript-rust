// @ts-check

// Runs calls of functions of another module that assign a variable. The OCaml
// compiler inlines them and can read the variable at another moment, or assign
// that of another copy (lam_bounded_vars.ml:176, lam_compile.ml:480-487). Here
// they are called. The values are the test.

import * as assert from "node:assert/strict";
import { readFile } from "node:fs/promises";
import * as path from "node:path";
import { pathToFileURL } from "node:url";
import { setup } from "#dev/process";

const { execBuildOrThrow, execClean } = setup(import.meta.dirname);

await execClean();
await execBuildOrThrow();

const file = path.join(import.meta.dirname, "lib", "es6", "src", "Main.mjs");
// The functions are called.
assert.match(await readFile(file, "utf8"), /Counter\.sum\(/);
assert.match(await readFile(file, "utf8"), /Escaping\.kept\(/);
const main = await import(pathToFileURL(file).href);

assert.equal(main.once(10), 14);
assert.deepEqual(main.twice(10, 20), [14, 25]);
assert.deepEqual(main.inCallback(10, [1, 2]), [17, 18]);
assert.deepEqual(main.loops(8, 1000), [3, 9]);

// The value is read before the closure assigns the variable.
let bump;
const runBump = () => bump();
assert.deepEqual(main.late(10, f => { bump = f; }, runBump), [10, 11]);
assert.deepEqual(main.lateRecord(10, r => { bump = r.bump; }, runBump), [10, 11]);
assert.deepEqual(main.lateArray(10, fs => { bump = fs[0]; }, runBump), [10, 11]);
assert.deepEqual(main.lateInLoop(10, f => { bump = f; }, runBump), [10, 10]);
assert.equal(main.old(5), 508);
assert.equal(main.oldRecord(5, f => f()), 507);
assert.equal(main.oldArray(5, f => f()), 507);

// Each function gives the same called from another module as from here.
const load = name =>
  import(pathToFileURL(path.join(path.dirname(file), `${name}.mjs`)).href);
const [shapes, calls] = [await load("Shapes"), await load("ShapeCalls")];
globalThis.find = x => x;
const run = f => {
  const seen = [];
  const value = f(x => {
    seen.push(x);
    assert.ok(seen.length < 100, "the loop ends");
    return x * 3 + seen.length;
  });
  return [value, seen];
};
for (const name of Object.keys(shapes)) {
  const wanted = run(k => shapes[name](7, 12, k));
  const locals = run(k => calls[`${name}Locals`](i => i * 5 + 2, () => k));
  assert.deepEqual(locals, wanted, `${name}, called with local variables`);
  const params = run(k => calls[`${name}Params`](k, 12, 7));
  assert.deepEqual(params, wanted, `${name}, called with parameters`);
}

// The assignment stands in a functor's body, in what an application in another
// module gives, in a functor's argument, or only in a closure.
const functors = await load("FunctorCalls");
const log = f => {
  const seen = [];
  return [f(x => seen.push(x)), seen];
};
const inputs = [
  [3, 1],
  [7, 2],
  [2, 9],
];
const wanted = {
  applied: [
    [174, []],
    [613, []],
    [156, []],
  ],
  appliedLazy: [
    [3, [1, 3]],
    [7, [2, 7]],
    [9, [9, 9]],
  ],
  argument: [
    [[27, 9], []],
    [[63, 18], []],
    [[28, 91], []],
  ],
  closure: [
    [18, [1]],
    [196, [2]],
    [6, [9]],
  ],
  closureKept: [
    [318, [1, 1]],
    [896, [2, 2]],
    [206, [9, 9]],
  ],
  lazySum: [
    [3, [1, 3]],
    [11, [2, 11]],
    [9, [9, 9]],
  ],
  nested: [
    [269, []],
    [7588, []],
    [751, []],
  ],
  sum: [
    [268, []],
    [3108, []],
    [18, []],
  ],
  total: [
    [428, []],
    [428, []],
    [428, []],
  ],
  twice: [
    [2729, []],
    [6378, []],
    [9881, []],
  ],
};
for (const [name, values] of Object.entries(wanted)) {
  const got = inputs.map(([p, q]) => log(k => functors[name](p, q, k)));
  assert.deepEqual(got, values, name);
}

// The new lowering prints the same.
await execClean();
await execBuildOrThrow([], {
  env: { ...process.env, RESCRIPT_BACKEND: "check" },
});
