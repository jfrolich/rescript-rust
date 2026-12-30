// @ts-check

// A record and a variant of another file are spread, whose fields and
// constructors have attributes with names that the spreading file has not.

import * as assert from "node:assert/strict";
import * as path from "node:path";
import { pathToFileURL } from "node:url";
import { setup } from "#dev/process";

const { execBuildOrThrow, execClean } = setup(import.meta.dirname);

await execClean();
await execBuildOrThrow();

const file = path.join(import.meta.dirname, "lib", "es6", "src", "Main.mjs");
const main = await import(pathToFileURL(file).href);
assert.deepEqual(main.made, { name: "a", size: 1, color: "red" });
assert.deepEqual(main.values, ["Empty", { TAG: "Full", _0: 2 }, "Other"]);

await execClean();
