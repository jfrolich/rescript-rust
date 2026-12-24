// @ts-check

// Runs JavaScript that needs parentheses where the OCaml compiler writes none.
// Its text for these does not parse or is another program, so there is no
// output to compare with: the values and the order of the effects are the test.
//
//   RESCRIPT_JS_PRINTER=oxc node input.js     the same for the opt-in printer

import * as assert from "node:assert/strict";
import * as fs from "node:fs";
import * as path from "node:path";
import { pathToFileURL } from "node:url";
import { setup } from "#dev/process";

const { execBuildOrThrow, execClean } = setup(import.meta.dirname);

await execClean();
await execBuildOrThrow();

/** @type {unknown[]} */
let seen = [];
let calls = 0;
let answer = true;
Object.assign(globalThis, {
  /** @param {unknown} value */
  see: value => void seen.push(value),
  num: () => ++calls,
  bool: () => answer,
  /**
   * @param {(props: object) => unknown} component
   * @param {object} props
   */
  jsx: (component, props) => component(props),
});

const lib = path.join(import.meta.dirname, "lib");
/**
 * @param {string} name
 * @returns {Promise<Record<string, any>>}
 */
const load = name =>
  import(pathToFileURL(path.join(lib, "es6", "src", name)).href);
const main = await load("Main.mjs");

/** @param {() => unknown} f */
function effects(f) {
  seen = [];
  return { result: f(), seen };
}

assert.deepEqual(effects(main.filterMapped), {
  result: [2, 3, 4],
  seen: [1, 2, 3],
});
assert.equal(main.inArray.length, 1);
assert.deepEqual(
  effects(() => main.inArray[0](1)),
  { result: 2, seen: [1] },
);
assert.deepEqual(effects(main.nested), { result: [2], seen: [1] });

// How often each calls `num`; its last call is the result.
for (const [name, count] of Object.entries({
  unusedObject: 3,
  unusedRecord: 3,
  unusedConstructor: 2,
  unusedVariant: 2,
  reservedField: 2,
  nestedObject: 3,
  sameField: 2,
  firstOfASequence: 4,
  unusedField: 3,
  oneField: 2,
  oneFieldNested: 2,
})) {
  calls = 0;
  assert.equal(main[name](), count, name);
}
assert.equal(main.negatedPower(2, 3), -8);
assert.equal(main.zeroMinusPower(2, 3), -8);
assert.equal(main.powerOfNegated(-2, 2), 4);
assert.equal(main.negatedIntPower(2, 3), -8);
assert.equal(main.notPower(2n, 3n), -9n);
assert.equal(main.powerOfNot(2n, 3n), -27n);
assert.equal(main.typeOfPower(2, 3), "number");
assert.ok(Number.isNaN(main.powerOfTypeOf(2, 3)));
assert.equal(await main.awaitedPower(2, 3), 8);
assert.equal(main.typeOfMember([1]), "object".length);

for (answer of [true, false]) {
  const result = main.hasInEither({ left: 1 }, { right: 1 }, "left");
  assert.equal(result, answer);
  assert.equal(main.hasEitherKey({ key: 1 }, "key"), answer);
}
assert.equal(main.comparedWithHas({ key: 1 }, false), true);
assert.equal(main.comparedWithHas({}, false), false);

assert.equal(
  main.sameFunction((/** @type {number} */ x) => x),
  false,
);
assert.equal(main.functionLength(), 2);
assert.equal(main.functionLengthUnderSome(), 2);
assert.equal(main.calledUnderSome, 2);
assert.equal(main.typeOfFunction(), "function");
assert.equal(main.functionOrNot(true)(1), 2);
assert.equal(main.functionOrNot(false), undefined);

assert.deepEqual(effects(() => main.loopOver([1, 2])).seen, ["start", 1, 2]);
assert.deepEqual(effects(() => main.loopFrom(2)).seen, ["start", 2, 3]);
assert.deepEqual(effects(() => main.countKeys({ k: 1 }, 2)).seen, [1, 2]);
assert.deepEqual(effects(() => main.countKeys({}, 2)).seen, [2]);
assert.deepEqual(effects(() => main.countToKeys({ k: 1 })).seen, [0, 1]);
assert.equal(main.twiceNegated(3), 3);
assert.equal(main.nameLength(1), "number".length);

// The package whose components Scoped.res names, below a scope with a dash.
const scoped = path.join(lib, "node_modules", "scoped-components");
fs.mkdirSync(scoped, { recursive: true });
fs.writeFileSync(
  path.join(scoped, "package.json"),
  JSON.stringify({ type: "module", exports: "./index.js" }),
);
fs.writeFileSync(
  path.join(scoped, "index.js"),
  `const scope = { card: props => "card " + props.title };
export { scope as "a-b" };
export const d = { "a-b": { card: props => "deep " + props.title } };
`,
);
const { card, deep } = await load("Scoped.mjs");
assert.equal(card(), "card one");
assert.equal(deep(), "deep two");

await execClean();
