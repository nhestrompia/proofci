import { after, test } from "node:test";
import assert from "node:assert/strict";

import { Cause, Effect } from "effect";
import { equivalence, expectedExit, generator, trailingOptionalInputs } from "./differential.mjs";

const hits = (seeds, make) => seeds.map(s => generator(s)(make));

test("generator biases optional toward the nothing value", () => {
  const type = { kind: "optional", inner: { kind: "number" }, nothing: "undefined" };
  const none = hits([...Array(20).keys()], type).filter(v => v === undefined).length;
  assert.ok(none >= 6, `only ${none}/20 generated values were undefined`);
});

test("generator covers nested optional layers independently", () => {
  const type = { kind: "optional", nothing: "undefined",
    inner: { kind: "optional", nothing: "null", inner: { kind: "number" } } };
  const values = [0, 1, 2, 3].map(s => generator(s, {}, true)(type));
  assert.ok(values.some(v => v === undefined), `no outer undefined in ${JSON.stringify(values)}`);
  assert.ok(values.some(v => v === null), `no inner null in ${JSON.stringify(values)}`);
  assert.ok(values.some(v => typeof v === "number"), `no present number in ${JSON.stringify(values)}`);
});

test("small optional scalar cases keep falsy present values independent of absence", () => {
  const optionalBoolean = { kind: "optional", nothing: "undefined", inner: { kind: "boolean" } };
  const booleans = [0, 1, 2, 3].map(s => trailingOptionalInputs([generator(2000 + s, {}, true)(optionalBoolean)], [optionalBoolean], s));
  assert.ok(booleans.some(v => v[0] === true), JSON.stringify(booleans));
  assert.ok(booleans.some(v => v[0] === false), JSON.stringify(booleans));
  assert.ok(booleans.some(v => v.length === 0), JSON.stringify(booleans));
  assert.ok(booleans.some(v => v.length === 1 && v[0] === undefined), JSON.stringify(booleans));

  const optionalNumber = { kind: "optional", nothing: "undefined", inner: { kind: "number" } };
  const numbers = [0, 1, 2, 3].map(s => generator(3000 + s, {}, true)(optionalNumber));
  assert.ok(numbers.includes(0), JSON.stringify(numbers));
});

test("generator omits exact-optional record fields without inventing present undefined", () => {
  const type = { kind: "record", lean: "R", fields: [
    { name: "x", omittable: true, type: { kind: "optional", nothing: "undefined", inner: { kind: "number" }, presentUndefined: false } },
    { name: "y", type: { kind: "number" } },
  ] };
  const values = [0, 1, 2, 3].map(s => generator(s, {}, true)(type));
  assert.ok(values.some(v => !Object.prototype.hasOwnProperty.call(v, "x")), "the key was never omitted");
  assert.ok(values.some(v => typeof v.x === "number"), "the key was never present");
  assert.ok(values.every(v => !Object.prototype.hasOwnProperty.call(v, "x") || typeof v.x === "number"), "a present undefined key was generated");
});

test("trailing optional inputs cover omission and explicit undefined", () => {
  const params = [{ kind: "number" }, { kind: "optional", nothing: "undefined", inner: { kind: "number" } }];
  assert.deepEqual(trailingOptionalInputs([5, 7], params, 0), [5, 7]);
  assert.deepEqual(trailingOptionalInputs([5, 7], params, 1), [5]);
  assert.deepEqual(trailingOptionalInputs([5, 7], params, 3), [5, undefined]);
  assert.deepEqual(trailingOptionalInputs([5, 7], params, 2), [5, 7]);

  const collapsed = [{ kind: "optional", nothing: "null", both: true, omittable: true, inner: { kind: "number" } }];
  assert.deepEqual(trailingOptionalInputs([null], collapsed, 1), []);
  assert.deepEqual(trailingOptionalInputs([null], collapsed, 3), [undefined]);

  const required = [{ kind: "optional", nothing: "null", inner: { kind: "number" } }];
  assert.deepEqual(trailingOptionalInputs([null], required, 1), [null]);
});

test("generator injects hypothesis literals into matching kinds", () => {
  const seeds = [...Array(40).keys()];
  const numbers = hits(seeds, { kind: "number" });
  assert.ok(numbers.every(Number.isSafeInteger));
  const biased = seeds.map(s => generator(s, { numbers: [20], strings: ["admin"] })({ kind: "number" }));
  assert.ok(biased.includes(20), "the `offset = 20` literal never appeared in 40 seeds");
  const strings = seeds.map(s => generator(s, { strings: ["admin"] })({ kind: "string" }));
  assert.ok(strings.includes("admin"), "the `tag = \"admin\"` literal never appeared in 40 seeds");
});

test("generator emits empty arrays sometimes", () => {
  const type = { kind: "array", item: { kind: "number" } };
  assert.ok(hits([...Array(40).keys()], type).some(v => v.length === 0));
});

test("generator emits fixed tuples of exactly the tuple arity", () => {
  const type = { kind: "tuple", elements: [{ kind: "number" }, { kind: "string" }, { kind: "boolean" }] };
  const values = hits([...Array(40).keys()], type);
  assert.ok(values.every(Array.isArray));
  assert.ok(values.every(v => v.length === 3));
  assert.ok(values.every(v => Number.isSafeInteger(v[0]) && typeof v[1] === "string" && typeof v[2] === "boolean"));
});


test("bigint type mismatches and circular outcome data stay unmodelled", () => {
  const effectNs = { Cause };
  const errors = [{ tag: "Boom", ctor: "Boom", lean: "Boom", fields: [{ name: "value", type: { kind: "bigint" } }] }];
  const result = { value: { kind: "number" }, errors };
  const wrongBigint = Effect.runSyncExit(Effect.fail({ _tag: "Boom", value: 1 }));
  assert.equal(expectedExit(effectNs, result, wrongBigint), "unmodelled");
  const rightBigint = Effect.runSyncExit(Effect.fail({ _tag: "Boom", value: 1n }));
  assert.match(expectedExit(effectNs, result, rightBigint), /Js\.Settled\.failed/);

  const node = { kind: "record", lean: "Node", fields: [{ name: "next", type: { kind: "recursive", lean: "Node" } }] };
  const circularNode = {};
  circularNode.next = circularNode;
  const circularFailure = Effect.runSyncExit(Effect.fail({ _tag: "Boom", value: circularNode }));
  const failureResult = { value: { kind: "number" }, errors: [{ tag: "Boom", ctor: "Boom", lean: "Boom", fields: [{ name: "value", type: node }] }] };
  assert.equal(expectedExit(effectNs, failureResult, circularFailure), "unmodelled");

  const circularSuccess = {};
  circularSuccess.next = circularSuccess;
  const success = Effect.runSyncExit(Effect.succeed(circularSuccess));
  assert.equal(expectedExit(effectNs, { value: node, errors: [] }, success), "unmodelled");
});

import { existsSync, mkdtempSync, mkdirSync, readdirSync, readFileSync, realpathSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import { callersOf, compile, differential, serviceTags } from "./differential.mjs";
import { translate } from "./translate.mjs";

const root = mkdtempSync(join(tmpdir(), "differential-"));
after(() => rmSync(root, { recursive: true, force: true }));
let cases_ = 0;
const project = files => {
  const dir = join(root, `p${cases_++}`);
  for (const [path, text] of Object.entries(files)) {
    mkdirSync(join(dir, path.split("/").slice(0, -1).join("/")), { recursive: true });
    writeFileSync(join(dir, path), text);
  }
  return dir;
};

const importError = async path => {
  try {
    await import(pathToFileURL(path).href);
    return null;
  } catch (error) {
    return error;
  }
};

const esmDeclarationProject = (runtime, files = {}) => project({
  "package.json": `{ "type": "module" }\n`,
  "a.ts": `import { value } from "./types.mjs";
export function target(x: number): number { return value + x; }
`,
  "types.d.mts": "export declare const value: number;\n",
  "types.mjs": runtime,
  ...files,
});

const compileEsmDeclaration = dir => compile(dir, ["a.ts", "types.d.mts", "types.mjs"],
  { "a.ts": { "./types.mjs": join(dir, "types.d.mts") } }, join(dir, "out"), [], { "a.ts": ["target"] });

test("compile emits only the statements the targets reach", () => {
  const dir = project({ "a.ts": `class Boom { constructor() { throw new Error("unrelated") } }
const boom = new Boom();
const STEP = 3;
function helper(a: number): number { return a + STEP; }
export function f(a: number): number { return helper(a); }
export function unrelated(): unknown { return boom; }
` });
  const out = join(dir, "out");
  const reasons = compile(dir, ["a.ts"], {}, out, [], { "a.ts": ["f"] });
  assert.deepEqual(reasons, {});
  const emitted = readFileSync(join(out, "a.mjs"), "utf8");
  assert.ok(!emitted.includes("Boom"), emitted);
  assert.ok(emitted.includes("helper"));
});

test("compile exposes a private `service:` tag the base declares in another file than the manifest names", () => {
  // The tag moved between base and pull request: offered to every base file, it goes
  // out as `__proofci_Tag` only where the base declares it.
  const dir = project({
    "store.ts": "class Tag { static key = 1; }\nexport function f(a: number): number { return a + Tag.key; }\n",
    "other.ts": "export function g(a: number): number { return a; }\n",
  });
  const services = [{ id: "tag", service: "src/replayStore.ts::Tag" }];
  const files = ["store.ts", "other.ts"];
  assert.deepEqual(serviceTags(services), { "src/replayStore.ts": ["Tag"] });
  const out = join(dir, "out");
  assert.deepEqual(compile(dir, files, {}, out, [], { "store.ts": ["f"], "other.ts": ["g"] }, serviceTags(services, files)), {});
  assert.match(readFileSync(join(out, "store.mjs"), "utf8"), /Tag as __proofci_Tag/);
  assert.doesNotMatch(readFileSync(join(out, "other.mjs"), "utf8"), /__proofci_Tag/);
  const manifestOnly = join(dir, "out-manifest");
  compile(dir, files, {}, manifestOnly, [], { "store.ts": ["f"], "other.ts": ["g"] }, serviceTags(services));
  assert.doesNotMatch(readFileSync(join(manifestOnly, "store.mjs"), "utf8"), /__proofci_Tag/);
});

test("compile fails closed when what a target needs is not there or is written elsewhere", () => {
  const dir = project({
    "missing.ts": "export function f(): number { return neverDeclared(); }\n",
    "shared.ts": `let s = 0;
s = 1;
export function f(): number { return s; }
` });
  const reasons = compile(dir, ["missing.ts", "shared.ts"], {}, join(dir, "out"), [],
    { "missing.ts": ["f"], "shared.ts": ["f"] });
  assert.match(reasons["missing.ts"], /neverDeclared.*not declared/);
  // A write to a kept name is kept, never dropped: the emitted module reproduces
  // the real state (s === 1).
  assert.equal(reasons["shared.ts"], undefined);
  assert.ok(readFileSync(join(dir, "out/shared.mjs"), "utf8").includes("s = 1"));
});

test("compile keeps a helper imported from another target's file", () => {
  const dir = project({
    "b.ts": `export function helper(x: number): number { return x * 2; }
class Boom { constructor() { throw new Error("x") } }
const b = new Boom();
export function other(): number { return 0; }
`,
    "a.ts": `import { helper } from "./b";
export function target(x: number): number { return helper(x); }
` });
  const reasons = compile(dir, ["a.ts", "b.ts"], { "a.ts": { "./b": join(dir, "b.ts") } }, join(dir, "out"),
    [], { "a.ts": ["target"], "b.ts": ["other"] });
  assert.deepEqual(reasons, {});
  const emitted = readFileSync(join(dir, "out/b.mjs"), "utf8");
  assert.ok(emitted.includes("helper"), emitted);
  assert.ok(!emitted.includes("Boom"), emitted);
});

test("compile fails closed for a kept declaration import with no runtime implementation", () => {
  const dir = project({
    "types.d.ts": "export declare const value: number;\n",
    "a.ts": `import { value } from "./types";
export function target(x: number): number { return typeof value === "number" ? x + 1 : x; }
` });
  const out = join(dir, "out");
  const reasons = compile(dir, ["a.ts", "types.d.ts"], { "a.ts": { "./types": join(dir, "types.d.ts") } }, out,
    [], { "a.ts": ["target"] });
  assert.match(reasons["a.ts"], /declaration file types\.d\.ts has no runnable implementation/);
  assert.equal(existsSync(join(out, "types.d.mjs")), false);
  assert.equal(existsSync(join(out, "a.mjs")), false);
  assert.equal(existsSync(out) && readdirSync(out).some(f => f.startsWith("__stand_in_")), false);
});

test("compile runs the adjacent CommonJS implementation a .d.ts describes", async () => {
  const dir = project({
    "types.d.ts": "export declare const value: number;\n",
    "types.js": "exports.value = 1;\n",
    "a.ts": `import { value } from "./types";
export function target(x: number): number { return typeof value === "number" ? x + 1 : x; }
` });
  const out = join(dir, "out");
  const reasons = compile(dir, ["a.ts", "types.d.ts"], { "a.ts": { "./types": join(dir, "types.d.ts") } }, out,
    [], { "a.ts": ["target"] });
  assert.deepEqual(reasons, {});
  assert.equal(readFileSync(join(out, "types.js"), "utf8"), "exports.value = 1;\n");
  assert.match(readFileSync(join(out, "a.mjs"), "utf8"), /from "\.\/types\.js"/);
  const module = await import(pathToFileURL(join(out, "a.mjs")));
  assert.equal(module.target(5), 6);
});

test("compile redirects a direct need on a declaration to its runtime implementation", async () => {
  const dir = project({
    "types.d.ts": "export declare const value: number;\n",
    "types.js": "exports.value = 1;\n",
  });
  const out = join(dir, "out");
  const reasons = compile(dir, ["types.d.ts"], {}, out, [], { "types.d.ts": ["value"] });
  assert.deepEqual(reasons, {});
  const module = await import(pathToFileURL(join(out, "types.js.mjs")));
  assert.equal(module.value, 1);
});

test("compile reports a direct need on a declaration-only file without compiling it", () => {
  const dir = project({ "types.d.ts": "export declare const value: number;\n" });
  const reasons = compile(dir, ["types.d.ts"], {}, join(dir, "out"), [], { "types.d.ts": ["value"] });
  assert.match(reasons["types.d.ts"], /declaration file types\.d\.ts has no runnable implementation/);
});

test("compile follows literal project-local requires in a declaration's CommonJS implementation", async () => {
  const dir = project({
    "types.d.ts": "export declare const value: number;\n",
    "types.js": "const { helper } = require('./helper');\nexports.value = helper;\n",
    "helper.js": "exports.helper = 1;\n",
    "a.ts": `import { value } from "./types";
export function target(x: number): number { return value + x; }
` });
  const out = join(dir, "out");
  const reasons = compile(dir, ["a.ts", "types.d.ts"], { "a.ts": { "./types": join(dir, "types.d.ts") } }, out,
    [], { "a.ts": ["target"] });
  assert.deepEqual(reasons, {});
  assert.equal(existsSync(join(out, "helper.js")), true);
  const module = await import(pathToFileURL(join(out, "a.mjs")));
  assert.equal(module.target(5), 6);
});

test("compile refuses a declaration implementation whose require graph cannot be isolated", () => {
  for (const [what, body, pattern] of [
    ["dynamic", "const name = './helper'; exports.value = require(name).helper;\n", /dynamic require/],
    ["package", "exports.value = require('dep').value;\n", /outside the compared project/],
  ]) {
    const dir = project({
      "types.d.ts": "export declare const value: number;\n",
      "types.js": body,
      "a.ts": `import { value } from "./types";
export function target(x: number): number { return value + x; }
` });
    const reasons = compile(dir, ["a.ts", "types.d.ts"], { "a.ts": { "./types": join(dir, "types.d.ts") } }, join(dir, "out"),
      [], { "a.ts": ["target"] });
    assert.match(reasons["a.ts"], pattern, what);
    assert.match(reasons["a.ts"], /declaration file types\.d\.ts/, what);
  }
});

test("compile refuses an ESM declaration implementation whose dependencies cannot be isolated", () => {
  for (const [what, body, pattern] of [
    ["package", "import { helper } from 'dep';\nexport const value = helper;\n", /outside the compared project/],
    ["dynamic", "export const value = 1;\nexport const load = () => import('./helper.mjs');\n", /dynamic import/],
  ]) {
    const dir = project({
      "types.d.mts": "export declare const value: number;\n",
      "types.mjs": body,
      "a.ts": `import { value } from "./types.mjs";
export function target(x: number): number { return value + x; }
` });
    const reasons = compile(dir, ["a.ts", "types.d.mts", "types.mjs"],
      { "a.ts": { "./types.mjs": join(dir, "types.d.mts") } }, join(dir, "out"), [], { "a.ts": ["target"] });
    assert.match(reasons["a.ts"], pattern, what);
    assert.match(reasons["a.ts"], /declaration file types\.d\.mts/, what);
  }
});

test("compile matches Node when ESM runtime resolution fails", async () => {
  for (const [what, runtime, files] of [
    ["file with trailing slash", "import { helper } from './helper.js/';\nexport const value = helper;\n", { "helper.js": "export const helper = 1;\n" }],
    ["extensionless", "import { helper } from './helper';\nexport const value = helper;\n", { "helper.js": "export const helper = 1;\n" }],
    ["missing", "import { helper } from './missing.js';\nexport const value = helper;\n", {}],
    ["directory index", "import { helper } from './dir';\nexport const value = helper;\n", { "dir/index.js": "export const helper = 1;\n" }],
    ["directory package main", "import { helper } from './dir';\nexport const value = helper;\n", {
      "dir/package.json": `{ "main": "real.js" }\n`, "dir/real.js": "export const helper = 1;\n" }],
    ["transitive", "import { helper } from './mid.mjs';\nexport const value = helper;\n", {
      "mid.mjs": "import { helper } from './helper';\nexport { helper };\n", "helper.js": "export const helper = 1;\n" }],
    ["named re-export", "export { helper as value } from './helper';\n", { "helper.js": "export const helper = 1;\n" }],
    ["star re-export", "export * from './mid.mjs';\n", {
      "mid.mjs": "export { helper as value } from './helper';\n", "helper.js": "export const helper = 1;\n" }],
  ]) {
    const dir = esmDeclarationProject(runtime, files);
    const actual = await importError(join(dir, "types.mjs"));
    assert.ok(actual, `${what}: actual Node unexpectedly loaded the runtime`);
    const reasons = compileEsmDeclaration(dir);
    assert.match(reasons["a.ts"] ?? "", /cannot be resolved|does not resolve|outside the compared project/, what);
  }
});

test("compile matches Node for explicit valid local ESM runtime files", async () => {
  for (const [what, runtime, files] of [
    ["hidden file", "import { helper } from './.helper.js';\nexport const value = helper;\n", { ".helper.js": "export const helper = 1;\n" }],
    ["explicit extension", "import { helper } from './helper.js';\nexport const value = helper;\n", { "helper.js": "export const helper = 1;\n" }],
    ["percent-encoded space", "import { helper } from './sp%20ace.js';\nexport const value = helper;\n", { "sp ace.js": "export const helper = 1;\n" }],
    ["percent character filename", "import { helper } from './sp%25ace.js';\nexport const value = helper;\n", { "sp%ace.js": "export const helper = 1;\n" }],
    ["hash filename", "import { helper } from './sp%23ace.js';\nexport const value = helper;\n", { "sp#ace.js": "export const helper = 1;\n" }],
    ["question-mark filename", "import { helper } from './sp%3Face.js';\nexport const value = helper;\n", { "sp?ace.js": "export const helper = 1;\n" }],
    ["empty import attributes", "import { helper } from './helper.js' with {};\nexport const value = helper;\n", { "helper.js": "export const helper = 1;\n" }],
    ["transitive", "import { helper } from './mid.mjs';\nexport const value = helper;\n", {
      "mid.mjs": "import { helper } from './helper.js';\nexport { helper };\n", "helper.js": "export const helper = 1;\n" }],
    ["named re-export", "export { helper as value } from './helper.js';\n", { "helper.js": "export const helper = 1;\n" }],
    ["star re-export", "export * from './mid.mjs';\n", {
      "mid.mjs": "export { helper as value } from './helper.js';\n", "helper.js": "export const helper = 1;\n" }],
    ["CommonJS", "import { helper } from './helper.cjs';\nexport const value = helper;\n", { "helper.cjs": "exports.helper = 1;\n" }],
  ]) {
    const dir = esmDeclarationProject(runtime, files);
    assert.equal(await importError(join(dir, "types.mjs")), null, what);
    const reasons = compileEsmDeclaration(dir);
    assert.deepEqual(reasons, {}, what);
    const module = await import(pathToFileURL(join(dir, "out/a.mjs")));
    assert.equal(module.target(5), 6, what);
  }
});

test("compile follows file URL and absolute ESM dependencies only inside the project", async () => {
  for (const kind of ["file URL", "absolute path"]) {
    const dir = esmDeclarationProject("", { "helper.js": "export const helper = 1;\n" });
    const target = join(dir, "helper.js");
    const spec = kind === "file URL" ? pathToFileURL(target).href : target;
    writeFileSync(join(dir, "types.mjs"), `import { helper } from ${JSON.stringify(spec)};\nexport const value = helper;\n`);
    assert.equal(await importError(join(dir, "types.mjs")), null, kind);
    assert.deepEqual(compileEsmDeclaration(dir), {}, kind);
    const module = await import(pathToFileURL(join(dir, "out/a.mjs")));
    assert.equal(module.target(5), 6, kind);
  }

  const outside = project({
    "pkg/package.json": `{ "type": "module" }\n`,
    "pkg/a.ts": `import { value } from "./types.mjs";
export function target(x: number): number { return value + x; }
`,
    "pkg/types.d.mts": "export declare const value: number;\n",
    "pkg/types.mjs": "",
    "outside.js": "export const helper = 1;\n",
  });
  const root = join(outside, "pkg");
  const spec = pathToFileURL(join(outside, "outside.js")).href;
  writeFileSync(join(root, "types.mjs"), `import { helper } from ${JSON.stringify(spec)};\nexport const value = helper;\n`);
  assert.equal(await importError(join(root, "types.mjs")), null);
  const reasons = compile(root, ["a.ts", "types.d.mts", "types.mjs"],
    { "a.ts": { "./types.mjs": join(root, "types.d.mts") } }, join(root, "out"), [], { "a.ts": ["target"] });
  assert.match(reasons["a.ts"] ?? "", /outside the compared project/);
});

test("compile conservatively refuses ESM runtime specifiers it cannot reproduce", async () => {
  for (const [what, spec, files] of [
    ["query", "./helper.js?proofci=1", { "helper.js": "export const helper = 1;\n" }],
    ["fragment", "./helper.js#proofci", { "helper.js": "export const helper = 1;\n" }],
    ["data URL", "data:text/javascript,export const helper = 1", {}],
    ["builtin", "node:fs", {}],
    ["package path", "./node_modules/dep/index.js", { "node_modules/dep/index.js": "export const helper = 1;\n" }],
  ]) {
    const dir = esmDeclarationProject(`import { helper } from ${JSON.stringify(spec)};\nexport const value = helper;\n`, files);
    if (what !== "builtin" && what !== "package path") assert.equal(await importError(join(dir, "types.mjs")), null, what);
    const reasons = compileEsmDeclaration(dir);
    assert.match(reasons["a.ts"] ?? "", /cannot be resolved|not a local file|outside the compared project|cannot isolate|package code/, what);
  }

  const attributed = esmDeclarationProject("import { helper } from './helper.js' with { type: 'json' };\nexport const value = helper;\n",
    { "helper.js": "export const helper = 1;\n" });
  assert.match(compileEsmDeclaration(attributed)["a.ts"] ?? "", /import attributes/);
});

test("compile refuses an indirect require in a declaration implementation", () => {
  const dir = project({
    "types.d.ts": "export declare const value: number;\n",
    "types.js": "const load = require;\nexports.value = load('./helper').helper;\n",
    "helper.js": "exports.helper = 1;\n",
    "a.ts": `import { value } from "./types";
export function target(x: number): number { return value + x; }
` });
  const reasons = compile(dir, ["a.ts", "types.d.ts"], { "a.ts": { "./types": join(dir, "types.d.ts") } }, join(dir, "out"),
    [], { "a.ts": ["target"] });
  assert.match(reasons["a.ts"], /uses require indirectly/);
});

test("compile never overwrites a copied package.json with its CommonJS marker", async () => {
  const dir = project({
    "package.json": `{ "type": "commonjs", "value": 1 }\n`,
    "types.d.ts": "export declare const value: number;\n",
    "types.js": "const manifest = require('./package.json');\nexports.value = manifest.value;\n",
    "a.ts": `import { value } from "./types";
export function target(x: number): number { return value + x; }
` });
  const out = join(dir, "out");
  const reasons = compile(dir, ["a.ts", "types.d.ts"], { "a.ts": { "./types": join(dir, "types.d.ts") } }, out,
    [], { "a.ts": ["target"] });
  assert.deepEqual(reasons, {});
  assert.match(readFileSync(join(out, "package.json"), "utf8"), /"value": 1/);
  const module = await import(pathToFileURL(join(out, "a.mjs")));
  assert.equal(module.target(5), 6);
});

test("compile points copied requires at the files Node resolved", async () => {
  const dir = project({
    "types.d.ts": "export declare const value: number;\n",
    "types.js": "exports.value = require('./dep').value + require('./linkdep').value + require('./link').value + require('./__up/helper.js').value;\n",
    "dep/index.js": "exports.value = 100;\n",
    "dep/package.json": `{ "main": "real.js" }\n`,
    "dep/real.js": "exports.value = 1;\n",
    "target.js": "exports.value = 2;\n",
    "__up/helper.js": "exports.value = 3;\n",
  });
  symlinkSync(join(dir, "target.js"), join(dir, "link.js"));
  symlinkSync(join(dir, "dep"), join(dir, "linkdep"), "dir");
  const out = join(dir, "out");
  const reasons = compile(dir, ["types.d.ts"], {}, out, [], { "types.d.ts": ["value"] });
  assert.deepEqual(reasons, {});
  const copied = readFileSync(join(out, "types.js"), "utf8");
  assert.ok(copied.includes(`require("./dep/real.js")`), copied);
  assert.ok(copied.includes(`require("./target.js")`), copied);
  assert.ok(copied.includes(`require("./__up__up/helper.js")`), copied);
  const module = await import(pathToFileURL(join(out, "types.js.mjs")));
  assert.equal(module.value, 7);
});

test("compile keeps a hidden copied require target relative", async () => {
  const dir = project({
    "types.d.ts": "export declare const value: number;\n",
    "types.js": "exports.value = require('./.dep.js').value;\n",
    ".dep.js": "exports.value = 4;\n",
  });
  const out = join(dir, "out");
  const reasons = compile(dir, ["types.d.ts"], {}, out, [], { "types.d.ts": ["value"] });
  assert.deepEqual(reasons, {});
  const copied = readFileSync(join(out, "types.js"), "utf8");
  assert.ok(copied.includes(`require("./.dep.js")`), copied);
  const module = await import(pathToFileURL(join(out, "types.js.mjs")));
  assert.equal(module.value, 4);
});

test("compile keeps trusted model libraries real inside an ESM declaration implementation", async () => {
  const dir = project({
    "types.d.mts": "export declare const value: number;\n",
    "types.mjs": "import { Effect } from 'effect';\nexport const value = Effect.runSync(Effect.succeed(1));\n",
    "a.ts": `import { value } from "./types.mjs";
export function target(x: number): number { return value + x; }
` });
  const modules = join(dirname(fileURLToPath(import.meta.url)), "node_modules");
  if (existsSync(modules)) symlinkSync(modules, join(dir, "node_modules"), "dir");
  const out = join(dir, "out");
  const reasons = compile(dir, ["a.ts", "types.d.mts", "types.mjs"],
    { "a.ts": { "./types.mjs": join(dir, "types.d.mts") } }, out, [], { "a.ts": ["target"] });
  assert.deepEqual(reasons, {});
  const module = await import(pathToFileURL(join(out, "a.mjs")));
  assert.equal(module.target(5), 6);
});

test("compile keeps constants read in parameter defaults and outside callback scopes", () => {
  const dir = project({
    "c.ts": `const LIMIT = 5;
export function f(n: number = LIMIT): number { return n; }
`,
    "d.ts": `const s = 9;
export function g(cb: (s: number) => number): number { return cb(s); }
` });
  const reasons = compile(dir, ["c.ts", "d.ts"], {}, join(dir, "out"), [], { "c.ts": ["f"], "d.ts": ["g"] });
  assert.deepEqual(reasons, {});
  assert.ok(readFileSync(join(dir, "out/c.mjs"), "utf8").includes("LIMIT"));
  assert.ok(readFileSync(join(dir, "out/d.mjs"), "utf8").includes("const s = 9"));
});

test("compile emits identical JavaScript for comment-only source differences", () => {
  const base = project({ "a.ts": "export function f(x: number): number { return x + 1; }\n" });
  const head = project({
    "a.ts": `// A long explanatory comment with no runtime meaning.
export function f(x: number): number { return x + /* inline note */ 1; }
` });
  compile(base, ["a.ts"], {}, join(base, "out"), [], { "a.ts": ["f"] });
  compile(head, ["a.ts"], {}, join(head, "out"), [], { "a.ts": ["f"] });
  assert.equal(readFileSync(join(head, "out/a.mjs"), "utf8"), readFileSync(join(base, "out/a.mjs"), "utf8"));
});

test("compile gives stand-ins stable names independent of module walk order", () => {
  const files = {
    "a.ts": `import { a } from "package-a";\nexport function f(): unknown { return a; }\n`,
    "b.ts": `import { b } from "package-b";\nexport function g(): unknown { return b; }\n`,
  };
  const first = project(files), second = project(files);
  compile(first, ["a.ts", "b.ts"], {}, join(first, "out"), [], { "a.ts": ["f"], "b.ts": ["g"] });
  compile(second, ["b.ts", "a.ts"], {}, join(second, "out"), [], { "a.ts": ["f"], "b.ts": ["g"] });
  const names = dir => readdirSync(dir).filter(f => f.startsWith("__stand_in_")).sort();
  const firstOut = join(first, "out"), secondOut = join(second, "out");
  assert.deepEqual(names(secondOut), names(firstOut));
  for (const name of names(firstOut)) {
    assert.equal(readFileSync(join(secondOut, name), "utf8"), readFileSync(join(firstOut, name), "utf8"));
  }
});

test("a workspace path cannot collide with a same-suffix package path", () => {
  const dir = project({
    "pkg/x.ts": "export function t(): number { return 1; }\n",
    "src/a.ts": "import { t } from '../pkg/x';\nexport function f(): number { return t(); }\n",
  });
  mkdirSync(join(root, "other/pkg"), { recursive: true });
  writeFileSync(join(root, "other/pkg/x.ts"), "export const u = 1;\n");
  const reasons = compile(dir, ["pkg/x.ts", "src/a.ts", "../other/pkg/x.ts"], {}, join(dir, "out"), [],
    { "pkg/x.ts": ["t"], "src/a.ts": ["f"], "../other/pkg/x.ts": ["u"] });
  assert.deepEqual(reasons, {});
  assert.ok(readFileSync(join(dir, "out/pkg/x.mjs"), "utf8").includes("function t"));
  assert.ok(readFileSync(join(dir, "out/__up/other/pkg/x.mjs"), "utf8").includes("const u"));
});

test("an aliased re-export seeds the source name, not the public name", () => {
  const dir = project({
    "b.ts": `export function orig(x: number): number { return x + 1; }
export function boom(): number { return 0; }
`,
    "a.ts": `export { orig as pub } from "./b";
export function local(x: number): number { return x; }
`,
    "c.ts": `import { pub } from "./a";
export function t(x: number): number { return pub(x); }
` });
  const imports = { "a.ts": { "./b": join(dir, "b.ts") }, "c.ts": { "./a": join(dir, "a.ts") } };
  const reasons = compile(dir, ["a.ts", "b.ts", "c.ts"], imports, join(dir, "out"), [],
    { "a.ts": ["local"], "b.ts": ["boom"], "c.ts": ["t"] });
  assert.deepEqual(reasons, {});
  assert.ok(readFileSync(join(dir, "out/b.mjs"), "utf8").includes("orig"));
});

test("an unused sibling import cannot pull a crashing initializer back", () => {
  const dir = project({
    "b.ts": `export function helper(x: number): number { return x + 1; }
export const boom = (() => { throw new Error("x") })();
`,
    "a.ts": `import { helper, boom } from "./b";
export function t(x: number): number { return helper(x); }
` });
  const reasons = compile(dir, ["a.ts", "b.ts"], { "a.ts": { "./b": join(dir, "b.ts") } }, join(dir, "out"), [],
    { "a.ts": ["t"], "b.ts": ["helper"] });
  assert.deepEqual(reasons, {});
  assert.ok(!readFileSync(join(dir, "out/b.mjs"), "utf8").includes("boom"));
});

// A dropped top-level statement can change what the kept code sees without
// assigning to it — each of these must run in the emitted module, exactly as
// real JavaScript runs it (pilot review: soundness of `isolate`).
const touches = {
  "push": `const TABLE: number[] = [];
TABLE.push(1);
export function t(): number { return TABLE.length; }`,
  "freeze": `const CONFIG = { a: 1 };
Object.freeze(CONFIG);
export function t(): number { return CONFIG.a; }`,
  "property write": `const LIMITS = { max: 0 };
LIMITS.max = 5;
export function t(): number { return LIMITS.max; }`,
  "map set": `const registry = new Map<string, number>();
const K = "k";
registry.set(K, 2);
export function t(): number { return registry.get(K) ?? -1; }`,
};
for (const [what, text] of Object.entries(touches)) {
  test(`a top-level ${what} on a kept name is never dropped`, () => {
    const dir = project({ "a.ts": text });
    const reasons = compile(dir, ["a.ts"], {}, join(dir, "out"), [], { "a.ts": ["t"] });
    assert.deepEqual(reasons, {});
  });
}

test("a kept mutation makes Node see what real JavaScript sees", async () => {
  const dir = project({
    "a.ts": `const TABLE: number[] = [];
TABLE.push(1);
export function t(): number { return TABLE.length; }
`,
  });
  compile(dir, ["a.ts"], {}, join(dir, "out"), [], { "a.ts": ["t"] });
  const { t } = await import(join(dir, "out/a.mjs"));
  assert.equal(t(), 1); // naive isolation would drop the push and see 0
});

test("a literal __up directory cannot collide with an escaped .. path", () => {
  const dir = project({
    "x.ts": `export function a(): number { return 1; }`,
    "__up/x.ts": `export function b(): number { return 2; }`,
    "../x.ts": `export function c(): number { return 3; }`,
  });
  // A workspace file resolved above root and a real directory named __up must
  // emit to different paths, both inside out/.
  const reasons = compile(dir, ["x.ts", "__up/x.ts", "../x.ts"], {}, join(dir, "out"), [],
    { "x.ts": ["a"], "__up/x.ts": ["b"], "../x.ts": ["c"] });
  assert.deepEqual(reasons, {});
  const out = join(dir, "out");
  assert.ok(readFileSync(join(out, "__up__up/x.mjs"), "utf8").includes("function b"));
  assert.ok(readFileSync(join(out, "__up/x.mjs"), "utf8").includes("function c"));
});

// Pilot regression: t3code — an unrelated `Schema.TaggedError` class in the same
// module must not crash the comparison of a pure target.
test("pilot: an unrelated Schema-like class in the same module never runs", () => {
  const dir = project({
    "a.ts": `class TaggedError extends (() => { throw new Error("schema init") })() {}
export function double(x: number): number { return x * 2; }
`,
  });
  const reasons = compile(dir, ["a.ts"], {}, join(dir, "out"), [], { "a.ts": ["double"] });
  assert.deepEqual(reasons, {});
  assert.ok(!readFileSync(join(dir, "out/a.mjs"), "utf8").includes("TaggedError"));
});

// Pilot regression: t3code — a constant imported from another workspace package
// (resolved above the package root) is emitted inside out/ and stays importable.
test("pilot: a constant imported across a workspace package boundary is kept", () => {
  const dir = project({
    "pkg/src/t.ts": `import { SINCE } from "../../shared/src/consts";
export function gate(v: number): number { return v >= SINCE ? 1 : 0; }
`,
    "../shared/src/consts.ts": `export const SINCE: number = 3;
`,
  });
  const imports = { "pkg/src/t.ts": { "../../shared/src/consts": join(dir, "../shared/src/consts.ts") } };
  const reasons = compile(dir, ["pkg/src/t.ts", "../shared/src/consts.ts"], imports, join(dir, "out"), [],
    { "pkg/src/t.ts": ["gate"], "../shared/src/consts.ts": ["SINCE"] });
  assert.deepEqual(reasons, {});
  const emitted = readFileSync(join(dir, "out/__up/shared/src/consts.mjs"), "utf8");
  assert.ok(emitted.includes("SINCE"));
  // The rewritten specifier must resolve to a file inside out/.
  const t = readFileSync(join(dir, "out/pkg/src/t.mjs"), "utf8");
  const spec = t.match(/from "([^"]+)"/)?.[1];
  assert.ok(spec, `no import specifier in ${t}`);
  const resolved = join(dir, "out/pkg/src", spec);
  assert.ok(resolved.startsWith(join(dir, "out")), `import escapes out/: ${resolved}`);
  assert.equal(readFileSync(resolved, "utf8"), emitted);
});

test("a side-effect statement is kept even when the worklist ends on a global", () => {
  const dir = project({
    "a.ts": `const TABLE: number[] = [];
TABLE.push(Math.max(1, 2));
export function t(): number { return TABLE.length; }
`,
  });
  const reasons = compile(dir, ["a.ts"], {}, join(dir, "out"), [], { "a.ts": ["t"] });
  assert.deepEqual(reasons, {});
  const emitted = readFileSync(join(dir, "out/a.mjs"), "utf8");
  assert.ok(emitted.includes("push"), emitted);
});

test("a never-called function body cannot keep its reads alive", () => {
  const dir = project({
    "a.ts": `const TABLE: number[] = [];
function unused(): string { return TABLE[0] + document.title; }
export function t(): number { return TABLE.length; }
`,
  });
  const reasons = compile(dir, ["a.ts"], {}, join(dir, "out"), [], { "a.ts": ["t"] });
  assert.deepEqual(reasons, {});
  assert.ok(!readFileSync(join(dir, "out/a.mjs"), "utf8").includes("unused"));
});

test("a kept import that feeds a local re-export still reaches the source module", () => {
  const dir = project({
    "b.ts": `export function helper(x: number): number { return x + 1; }`,
    "a.ts": `import { helper } from "./b";
export { helper };
export function t(x: number): number { return helper(x); }
` });
  const reasons = compile(dir, ["a.ts", "b.ts"], { "a.ts": { "./b": join(dir, "b.ts") } }, join(dir, "out"), [],
    { "a.ts": ["t"], "b.ts": ["helper"] });
  assert.deepEqual(reasons, {});
  assert.ok(readFileSync(join(dir, "out/b.mjs"), "utf8").includes("helper"));
});

test("an export alias keeps the declaration it re-exports", () => {
  const dir = project({
    "a.ts": `function internal(): number { return 7; }
export { internal as pub };
export function t(): number { return 1; }
` });
  const reasons = compile(dir, ["a.ts"], {}, join(dir, "out"), [], { "a.ts": ["t", "pub"] });
  assert.deepEqual(reasons, {});
  assert.ok(readFileSync(join(dir, "out/a.mjs"), "utf8").includes("internal"));
});

test("static class initialization touching a kept name runs", () => {
  const dir = project({
    "a.ts": `const TABLE: number[] = [];
class C { static n = TABLE.push(1); }
export function t(): number { return TABLE.length; }
`,
  });
  const reasons = compile(dir, ["a.ts"], {}, join(dir, "out"), [], { "a.ts": ["t"] });
  assert.deepEqual(reasons, {});
  assert.ok(readFileSync(join(dir, "out/a.mjs"), "utf8").includes("static n"));
});

test("a computed class member name touching a kept name runs", () => {
  const dir = project({
    "a.ts": `const KEYS = { m: "seen" };
class C { [KEYS.m]() { return 1; } }
export function t(): string { return KEYS.m; }
`,
  });
  const reasons = compile(dir, ["a.ts"], {}, join(dir, "out"), [], { "a.ts": ["t"] });
  assert.deepEqual(reasons, {});
  assert.ok(readFileSync(join(dir, "out/a.mjs"), "utf8").includes("[KEYS.m]"));
});

test("a static initializer that writes a module variable keeps its declaration", () => {
  const dir = project({
    "a.ts": `let MOD: number;
const TABLE: number[] = [];
class C { static x = (TABLE.push(1), MOD = 7); }
export function t(): number { return TABLE.length + MOD; }
`,
  });
  const reasons = compile(dir, ["a.ts"], {}, join(dir, "out"), [], { "a.ts": ["t"] });
  assert.deepEqual(reasons, {});
  assert.ok(readFileSync(join(dir, "out/a.mjs"), "utf8").includes("let MOD"));
});

test("a computed method name is evaluated in the enclosing scope, not the method's", () => {
  const dir = project({
    "a.ts": `const x = "m";
class C { [x](x: number) { return x; } }
export function t(): string { return x; }
`,
  });
  const reasons = compile(dir, ["a.ts"], {}, join(dir, "out"), [], { "a.ts": ["t"] });
  assert.deepEqual(reasons, {});
  assert.ok(readFileSync(join(dir, "out/a.mjs"), "utf8").includes("const x"));
});

test("a class's own name inside its body never means an outer declaration", () => {
  const dir = project({
    "a.ts": `const C = class C { static s = C.y; static y = 1; };
const TABLE: number[] = [];
export function t(): number { return TABLE.length; }
`,
  });
  const reasons = compile(dir, ["a.ts"], {}, join(dir, "out"), [], { "a.ts": ["t"] });
  assert.deepEqual(reasons, {});
  assert.ok(!readFileSync(join(dir, "out/a.mjs"), "utf8").includes("class C"));
});

test("a call to a module function that mutates a kept name is kept", () => {
  const dir = project({
    "a.ts": `const TABLE: number[] = [];
function init(): void { TABLE.push(1); }
init();
export function f(): number { return TABLE.length; }
`,
  });
  const reasons = compile(dir, ["a.ts"], {}, join(dir, "out"), [], { "a.ts": ["f"] });
  assert.deepEqual(reasons, {});
  assert.ok(readFileSync(join(dir, "out/a.mjs"), "utf8").includes("init()"));
});

test("a binding statement calling a module function that mutates a kept name is kept", () => {
  const dir = project({
    "a.ts": `const TABLE: number[] = [];
function init(): number { TABLE.push(1); return 1; }
const ready = init();
export function f(): number { return TABLE.length; }
`,
  });
  const reasons = compile(dir, ["a.ts"], {}, join(dir, "out"), [], { "a.ts": ["f"] });
  assert.deepEqual(reasons, {});
  assert.ok(readFileSync(join(dir, "out/a.mjs"), "utf8").includes("init()"));
});

test("transitive: init -> fill -> TABLE.push is kept", () => {
  const dir = project({
    "a.ts": `const TABLE: number[] = [];
function fill(): void { TABLE.push(1); }
function init(): void { fill(); }
init();
export function f(): number { return TABLE.length; }
`,
  });
  const reasons = compile(dir, ["a.ts"], {}, join(dir, "out"), [], { "a.ts": ["f"] });
  assert.deepEqual(reasons, {});
  const emitted = readFileSync(join(dir, "out/a.mjs"), "utf8");
  assert.ok(emitted.includes("init()"), emitted);
});

test("a property read of a module callable does not expand its body", () => {
  const dir = project({
    "a.ts": `const TABLE: number[] = [];
class Handler { static { Math.random(); } m(): number { return TABLE[0]; } }
const label = Handler.name;
export function f(): number { return TABLE.length; }
`,
  });
  const reasons = compile(dir, ["a.ts"], {}, join(dir, "out"), [], { "a.ts": ["f"] });
  assert.deepEqual(reasons, {});
  assert.ok(!readFileSync(join(dir, "out/a.mjs"), "utf8").includes("class Handler"));
});

test("indirect invocations still count as calls: (init)(), init.call, forEach(init)", () => {
  for (const site of ["(init)();", "init.call(undefined);", "[0].forEach(init);"]) {
    const dir = project({
      "a.ts": `const TABLE: number[] = [];
function init(): void { TABLE.push(1); }
${site}
export function f(): number { return TABLE.length; }
`,
    });
    const reasons = compile(dir, ["a.ts"], {}, join(dir, "out"), [], { "a.ts": ["f"] });
    assert.deepEqual(reasons, {}, site);
    assert.ok(readFileSync(join(dir, "out/a.mjs"), "utf8").includes("function init"), site);
  }
});

test("a top-level throw that aborts the module is kept", () => {
  const dir = project({
    "a.ts": `export function f(): number { return 1; }
throw new Error("not in this environment");
`,
  });
  const reasons = compile(dir, ["a.ts"], {}, join(dir, "out"), [], { "a.ts": ["f"] });
  assert.deepEqual(reasons, {});
  assert.ok(readFileSync(join(dir, "out/a.mjs"), "utf8").includes("throw new Error"), "the throw must be emitted");
});

test("a throw that stays lazy or is caught is still dropped", () => {
  const dir = project({
    "a.ts": `export function f(): number { return 1; }
function unused(): void { throw new Error("lazy"); }
try { throw new Error("caught"); } catch {}
export function g(): number { return 2; }
`,
  });
  const reasons = compile(dir, ["a.ts"], {}, join(dir, "out"), [], { "a.ts": ["f", "g"] });
  assert.deepEqual(reasons, {});
  const out = readFileSync(join(dir, "out/a.mjs"), "utf8");
  assert.ok(!out.includes("unused"), "the lazy throw's function must be dropped");
  assert.ok(!out.includes("caught"), "the swallowed throw has no effect and is dropped");
});

test("a typeof-window-guarded throw evaluates its guard and stays out of the way", () => {
  const dir = project({
    "a.ts": `export function f(): number { return 1; }
if (typeof window !== "undefined") throw new Error("browser only");
`,
  });
  const reasons = compile(dir, ["a.ts"], {}, join(dir, "out"), [], { "a.ts": ["f"] });
  assert.deepEqual(reasons, {});
});
const sig = params => ({ "a.ts::f": { file: "a.ts", name: "f", params, result: { kind: "number" }, exported: true, async: false } });
const run = (root, base, signatures) =>
  equivalence({ root, base, out: join(root, "eq"), signatures, files: ["a.ts"], imports: {}, cases: 60 });

test("equivalence: an identical refactor compares clean", async () => {
  const base = project({ "a.ts": "function h(x: number): number { return x + 1; }\nexport function f(x: number): number { return h(x); }\n" });
  const head = project({ "a.ts": "export function f(x: number): number { return x + 1; }\n" });
  assert.equal((await run(head, base, sig([{ kind: "number" }]))).equivalence["a.ts::f"].state, "same");
});

test("equivalence: a changed condition is reported with the differing inputs", async () => {
  const base = project({ "a.ts": "export function f(x: number): number { return x > 0 ? x : 0; }\n" });
  const head = project({ "a.ts": "export function f(x: number): number { return x > 0 ? x : 1; }\n" });
  const entry = (await run(head, base, sig([{ kind: "number" }]))).equivalence["a.ts::f"];
  assert.equal(entry.state, "differ");
  assert.ok(entry.count >= 1);
  assert.match(entry.differences[0], /^a\.ts::f\(.+\) — base returned .+, pull request returned .+$/);
});

test("equivalence: a function the base never had is skipped, not compared", async () => {
  const base = project({ "a.ts": "export const k = 1;\n" });
  const head = project({ "a.ts": "export function f(x: number): number { return x; }\n" });
  assert.equal((await run(head, base, sig([{ kind: "number" }]))).equivalence["a.ts::f"].state, "new");
});

test("equivalence: a target that is not exported is still compared", async () => {
  // The emitted module appends the export a wanted name lacks — a private target is
  // loadable the same way, so it is compared rather than guessed.
  const base = project({ "a.ts": "export function f(x: number): number { return x + 1; }\n" });
  const head = project({ "a.ts": "export function f(x: number): number { return x + 2; }\n" });
  const signatures = { "a.ts::f": { file: "a.ts", name: "f", params: [{ kind: "number" }], result: { kind: "number" }, exported: false, async: false } };
  const entry = (await run(head, base, signatures)).equivalence["a.ts::f"];
  assert.equal(entry.state, "differ");
});

// The base checkout doesn't go through the translator, so its imports are resolved in the
// check — with the same rules the candidate's were, or real base code becomes a stand-in.
test("equivalence: a `.js` import resolves to its `.ts` file on the base too", async () => {
  const files = {
    "a.ts": `import { h } from "./helper.js";\nexport function f(x: number): number { return h(x); }\n`,
    "helper.ts": "export function h(x: number): number { return x + 1; }\n",
  };
  const base = project(files), head = project(files);
  const imports = { "a.ts": { "./helper.js": realpathSync(join(head, "helper.ts")) } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: sig([{ kind: "number" }]), files: Object.keys(files), imports, cases: 60 });
  assert.equal(result.equivalence["a.ts::f"].state, "same");
});

test("equivalence: tsconfig path aliases resolve on the base too", async () => {
  const files = {
    "tsconfig.json": `{ "compilerOptions": { "paths": { "@lib": ["lib/helper.ts"] } } }`,
    "a.ts": `import { h } from "@lib";\nexport function f(x: number): number { return h(x); }\n`,
    "lib/helper.ts": "export function h(x: number): number { return x + 1; }\n",
  };
  const base = project(files), head = project(files);
  const imports = { "a.ts": { "@lib": realpathSync(join(head, "lib/helper.ts")) } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: sig([{ kind: "number" }]), files: ["a.ts", "lib/helper.ts"], imports, cases: 60 });
  assert.equal(result.equivalence["a.ts::f"].state, "same");
});

test("equivalence: a bare import that matches a local filename stays a stand-in", async () => {
  // No `baseUrl` declared anywhere: `helper` resolves nowhere, so both sides stand it in
  // and `h(x)` throws identically.
  const files = {
    "a.ts": `import { h } from "helper";\nexport function f(x: number): number { return h(x); }\n`,
    "helper.ts": "export function h(x: number): number { return x + 1; }\n",
  };
  const base = project(files), head = project(files);
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: sig([{ kind: "number" }]), files: ["a.ts"], imports: {}, cases: 60 });
  assert.equal(result.equivalence["a.ts::f"].state, "same");
});

test("equivalence: a declared baseUrl resolves on the base too", async () => {
  // The base still imports by its tsconfig `baseUrl`, the pull request switched to a
  // relative import — a style refactor must not read as a behaviour change.
  const cfg = `{ "compilerOptions": { "baseUrl": "." } }`;
  const base = project({
    "tsconfig.json": cfg,
    "a.ts": `import { h } from "helper";\nexport function f(x: number): number { return h(x); }\n`,
    "helper.ts": "export function h(x: number): number { return x + 1; }\n",
  });
  const head = project({
    "a.ts": `import { h } from "./helper";\nexport function f(x: number): number { return h(x); }\n`,
    "helper.ts": "export function h(x: number): number { return x + 1; }\n",
  });
  const imports = { "a.ts": { "./helper": realpathSync(join(head, "helper.ts")) } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: sig([{ kind: "number" }]), files: ["a.ts", "helper.ts"], imports, cases: 60 });
  assert.equal(result.equivalence["a.ts::f"].state, "same");
});

test("equivalence: a declared baseUrl resolves on the candidate too", async () => {
  // The other direction: the base is relative, the pull request switched to the baseUrl
  // import the protected tsconfig already declared — which the translator does not resolve.
  // The check fills it under the protected configuration.
  const cfg = `{ "compilerOptions": { "baseUrl": "." } }`;
  const base = project({
    "tsconfig.json": cfg,
    "a.ts": `import { h } from "./helper";\nexport function f(x: number): number { return h(x); }\n`,
    "helper.ts": "export function h(x: number): number { return x + 1; }\n",
  });
  const head = project({
    "tsconfig.json": cfg,
    "a.ts": `import { h } from "helper";\nexport function f(x: number): number { return h(x); }\n`,
    "helper.ts": "export function h(x: number): number { return x + 1; }\n",
  });
  // The translator's map lacks "helper" (its program has no baseUrl); the check fills it.
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: sig([{ kind: "number" }]), files: ["a.ts"], imports: {}, cases: 60 });
  assert.equal(result.equivalence["a.ts::f"].state, "same");
});

test("equivalence: a declared paths alias resolves on the base too", async () => {
  // The base imports through its tsconfig `paths` alias; the pull request switched to a
  // relative import — again a style refactor, not a behaviour change.
  const cfg = `{ "compilerOptions": { "baseUrl": ".", "paths": { "@lib/*": ["lib/*"] } } }`;
  const base = project({
    "tsconfig.json": cfg,
    "a.ts": `import { h } from "@lib/helper";\nexport function f(x: number): number { return h(x); }\n`,
    "lib/helper.ts": "export function h(x: number): number { return x + 1; }\n",
  });
  const head = project({
    "a.ts": `import { h } from "./lib/helper";\nexport function f(x: number): number { return h(x); }\n`,
    "lib/helper.ts": "export function h(x: number): number { return x + 1; }\n",
  });
  const imports = { "a.ts": { "./lib/helper": realpathSync(join(head, "lib/helper.ts")) } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: sig([{ kind: "number" }]), files: ["a.ts", "lib/helper.ts"], imports, cases: 60 });
  assert.equal(result.equivalence["a.ts::f"].state, "same");
});

test("equivalence: a test tsconfig's resolution does not apply", async () => {
  // Only `tsconfig.jest.json` declares the baseUrl that points at mocks — production
  // never resolves it, so neither side may. Otherwise the base runs the mock while the
  // candidate keeps its stand-in, faking a difference.
  const files = {
    "tsconfig.json": `{ "compilerOptions": {} }`,
    "tsconfig.jest.json": `{ "compilerOptions": { "baseUrl": "test" } }`,
    "a.ts": `import { d } from "db";\nexport function f(x: number): number { return d() + x; }\n`,
    "test/mocks/db.ts": "export function d(): number { return -1; }\n",
  };
  const base = project(files), head = project(files);
  const imports = { "a.ts": { "db": realpathSync(join(head, "test/mocks/db.ts")) + ".missing" } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: sig([{ kind: "number" }]), files: ["a.ts"], imports, cases: 60 });
  assert.equal(result.equivalence["a.ts::f"].state, "same");
});

test("equivalence: .d.ts, .d.mts and .d.cts resolution runs the adjacent runtime implementation", async () => {
  const variants = [
    ["./types", "types.d.ts", "types.js", value => `exports.value = ${value};\n`],
    ["./types.mjs", "types.d.mts", "types.mjs", value => `export const value = ${value};\n`],
    ["./types.cjs", "types.d.cts", "types.cjs", value => `exports.value = ${value};\n`],
  ];
  for (const [specifier, declaration, implementation, text] of variants) {
    const source = `import { value } from "${specifier}";\nexport function f(x: number): number { return value + x; }\n`;
    const base = project({
      "a.ts": source,
      [declaration]: "export declare const value: number;\n",
      [implementation]: text(2),
    });
    const head = project({
      "a.ts": source,
      [declaration]: "export declare const value: number;\n",
      [implementation]: text(1),
    });
    const result = await equivalence({ root: head, base, out: join(head, "eq"),
      signatures: sig([{ kind: "number" }]), files: ["a.ts", declaration, implementation], imports: {}, cases: 20, broad: false });
    assert.equal(result.equivalence["a.ts::f"].state, "differ", declaration);
  }
});

test("equivalence: declaration runtime implementations are followed through transitive and re-exported dependencies", async () => {
  const declaration = "export declare const value: number;\n";
  const variants = [
    ["transitive", {
      "a.ts": "import { g } from './b';\nexport function f(x: number): number { return g(x); }\n",
      "b.ts": "import { value } from './types';\nexport function g(x: number): number { return value + x; }\n",
    }],
    ["named re-export", {
      "a.ts": "import { value } from './barrel';\nexport function f(x: number): number { return value + x; }\n",
      "barrel.ts": "export { value } from './types';\n",
    }],
    ["star re-export", {
      "a.ts": "import { value } from './barrel';\nexport function f(x: number): number { return value + x; }\n",
      "barrel.ts": "export * from './types';\n",
    }],
  ];
  for (const [what, files] of variants) {
    const base = project({ ...files, "types.d.ts": declaration, "types.js": "exports.value = 2;\n" });
    const head = project({ ...files, "types.d.ts": declaration, "types.js": "exports.value = 1;\n" });
    const result = await equivalence({ root: head, base, out: join(head, "eq"),
      signatures: sig([{ kind: "number" }]), files: [...Object.keys(files), "types.d.ts", "types.js"], imports: {}, cases: 20, broad: false });
    assert.equal(result.equivalence["a.ts::f"].state, "differ", what);
  }
});

test("equivalence: unavailable declaration runtimes fail closed through direct, transitive and re-exported dependencies", async () => {
  const declaration = "export declare const value: number;\n";
  const variants = [
    ["direct", {
      "a.ts": plus => `import { value } from "./types";\nexport function f(x: number): number { return typeof value === "number" ? x + ${plus} : x; }\n`,
    }],
    ["transitive", {
      "a.ts": () => `import { g } from "./b";\nexport function f(x: number): number { return g(x); }\n`,
      "b.ts": plus => `import { value } from "./types";\nexport function g(x: number): number { return typeof value === "number" ? x + ${plus} : x; }\n`,
    }],
    ["named re-export", {
      "a.ts": plus => `import { value } from "./barrel";\nexport function f(x: number): number { return typeof value === "number" ? x + ${plus} : x; }\n`,
      "barrel.ts": () => `export { value } from "./types";\n`,
    }],
    ["star re-export", {
      "a.ts": plus => `import { value } from "./barrel";\nexport function f(x: number): number { return typeof value === "number" ? x + ${plus} : x; }\n`,
      "barrel.ts": () => `export * from "./types";\n`,
    }],
  ];
  for (const [what, factories] of variants) {
    const make = plus => Object.fromEntries(Object.entries(factories).map(([file, text]) => [file, text(plus)]));
    const base = project({ ...make(2), "types.d.ts": declaration });
    const head = project({ ...make(1), "types.d.ts": declaration });
    const files = Object.keys({ ...make(1), "types.d.ts": declaration });
    const required = await equivalence({ root: head, base, out: join(head, "eq-required"),
      signatures: sig([{ kind: "number" }]), files, imports: {}, cases: 10, broad: false });
    assert.equal(required.equivalence["a.ts::f"].state, "uncomparable", what);
    assert.match(required.equivalence["a.ts::f"].reason, /declaration file types\.d\.ts has no runnable implementation/, what);
    const advisory = await equivalence({ root: head, base, out: join(head, "eq-broad"),
      signatures: {}, files, imports: {}, cases: 10, broad: true });
    assert.equal(advisory.equivalence["a.ts::f"].state, "skipped", what);
    assert.match(advisory.equivalence["a.ts::f"].reason, /declaration file types\.d\.ts has no runnable implementation/, what);
    assert.equal(advisory.broad.compared, 0, what);
    assert.ok(advisory.broad.skipped >= 1, what);
  }
});

test("equivalence: Node-invalid ESM runtime resolution is uncomparable required and skipped broad", async () => {
  const make = marker => ({
    "package.json": `{ "type": "module" }\n`,
    "a.ts": `import { value } from "./types.mjs";
export function f(x: number): number { return value + x; }
`,
    "types.d.mts": "export declare const value: number;\n",
    "types.mjs": `// ${marker}
import { helper } from "./helper";
export const value = helper;
`,
    "helper.js": "export const helper = 1;\n",
  });
  const base = project(make("base")), head = project(make("head"));
  assert.ok(await importError(join(head, "types.mjs")), "actual Node unexpectedly resolved the extensionless import");
  const files = ["a.ts", "types.d.mts", "types.mjs", "helper.js"];
  const required = await equivalence({ root: head, base, out: join(head, "eq-required"),
    signatures: sig([{ kind: "number" }]), files, imports: {}, cases: 10, broad: false });
  const requiredEntry = required.equivalence["a.ts::f"];
  assert.equal(requiredEntry.state, "uncomparable");
  assert.match(requiredEntry.reason, /cannot be resolved|does not resolve/);
  const advisory = await equivalence({ root: head, base, out: join(head, "eq-broad"),
    signatures: {}, files, imports: {}, cases: 10, broadOnly: true });
  const entry = advisory.equivalence["a.ts::f"];
  assert.equal(entry?.state, "skipped");
  assert.equal(entry?.broad, true);
  assert.match(entry?.reason ?? "", /cannot be resolved|does not resolve|no runnable implementation/);
  assert.equal(advisory.broad.compared, 0);
  assert.equal(advisory.broad.skipped, 1);
});

test("equivalence: a declaration runtime missing on either side is uncomparable", async () => {
  const declaration = "export declare const value: number;\n";
  for (const missing of ["head", "base"]) {
    const source = plus => `import { value } from "./types";\nexport function f(x: number): number { return typeof value === "number" ? x + ${plus} : x; }\n`;
    const baseFiles = { "a.ts": source(2), "types.d.ts": declaration };
    const headFiles = { "a.ts": source(1), "types.d.ts": declaration };
    if (missing !== "base") baseFiles["types.js"] = "exports.value = 1;\n";
    if (missing !== "head") headFiles["types.js"] = "exports.value = 1;\n";
    const base = project(baseFiles), head = project(headFiles);
    const result = await equivalence({ root: head, base, out: join(head, "eq"),
      signatures: sig([{ kind: "number" }]), files: ["a.ts", "types.d.ts", "types.js"], imports: {}, cases: 10, broad: false });
    assert.equal(result.equivalence["a.ts::f"].state, "uncomparable", missing);
    assert.match(result.equivalence["a.ts::f"].reason, /declaration file types\.d\.ts has no runnable implementation/, missing);
  }
});

test("equivalence: deleting a declaration implementation skips its advisory callers", async () => {
  const declaration = "export declare const value: number;\n";
  const source = "import { value } from \"./types\";\nexport function f(x: number): number { return value + x; }\n";
  const base = project({
    "a.ts": source,
    "types.d.ts": declaration,
    "types.js": "exports.value = 1;\n",
  });
  const head = project({ "a.ts": source, "types.d.ts": declaration });
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {}, files: ["a.ts", "types.d.ts"], imports: {}, cases: 10, broad: true });
  assert.equal(result.equivalence["a.ts::f"].state, "skipped");
  assert.match(result.equivalence["a.ts::f"].reason, /declaration file types\.d\.ts has no runnable implementation/);
  assert.equal(result.broad.exports, 1);
  assert.equal(result.broad.compared, 0);
  assert.equal(result.broad.skipped, 1);
});

test("equivalence: broad follows copied require edges through directory and file targets", async () => {
  const declaration = "export declare const value: number;\n";
  const source = "import { value } from \"./types\";\nexport function f(x: number): number { return x + value; }\n";
  const files = ["a.ts", "types.d.ts", "types.js", "dep/real.js", "dep/index.js"];
  for (const [what, types, changed] of [
    ["directory", "require(\"./dep/index.js\"); exports.value = require(\"./dep\").value;\n", "dep/real.js"],
    ["transitive", "exports.value = require(\"./dep/index.js\").value;\n", "dep/index.js"],
  ]) {
    const make = value => ({
      "a.ts": source,
      "types.d.ts": declaration,
      "types.js": types,
      "dep/package.json": `{ "main": "real.js" }`,
      "dep/real.js": `exports.value = ${changed === "dep/real.js" ? value : 10};\n`,
      "dep/index.js": `exports.value = ${changed === "dep/index.js" ? value : 10};\n`,
    });
    const base = project(make(1)), head = project(make(2));
    const required = await equivalence({ root: head, base, out: join(head, "eq-required"),
      signatures: sig([{ kind: "number" }]), files, imports: {}, cases: 10, broad: false });
    assert.equal(required.equivalence["a.ts::f"].state, "differ", what);
    const advisory = await equivalence({ root: head, base, out: join(head, "eq-broad"),
      signatures: {}, files, imports: {}, cases: 10, broadOnly: true });
    const entry = advisory.equivalence["a.ts::f"];
    assert.equal(entry?.state, "differ", what);
    assert.equal(entry?.broad, true, what);
    assert.equal(advisory.broad.compared, 1, what);
  }
});

test("equivalence: broad detects a changed literal require resolution", async () => {
  const declaration = "export declare const value: number;\n";
  const source = "import { value } from \"./types\";\nexport function f(x: number): number { return x + value; }\n";
  const listed = ["a.ts", "types.d.ts", "types.js", "dep/real.js", "dep/index.js"];
  for (const [what, types, baseMain, headMain, headHasReal] of [
    ["package-main redirect", "require(\"./dep/index.js\"); exports.value = require(\"./dep\").value;\n", "real.js", "index.js", true],
    ["deleted main with index fallback", "exports.value = require(\"./dep\").value;\n", "real.js", "real.js", false],
  ]) {
    const make = (main, hasReal) => ({
      "a.ts": source,
      "types.d.ts": declaration,
      "types.js": types,
      "dep/package.json": `{ "main": "${main}" }`,
      ...(hasReal ? { "dep/real.js": "exports.value = 1;\n" } : {}),
      "dep/index.js": "exports.value = 10;\n",
    });
    const base = project(make(baseMain, true)), head = project(make(headMain, headHasReal));
    const files = listed.filter(file => existsSync(join(head, file)));
    const required = await equivalence({ root: head, base, out: join(head, "eq-required"),
      signatures: sig([{ kind: "number" }]), files, imports: {}, cases: 10, broad: false });
    assert.equal(required.equivalence["a.ts::f"].state, "differ", what);
    const advisory = await equivalence({ root: head, base, out: join(head, "eq-broad"),
      signatures: {}, files, imports: {}, cases: 10, broad: true, broadOnly: true });
    const entry = advisory.equivalence["a.ts::f"];
    assert.equal(entry?.state, "differ", what);
    assert.equal(entry?.broad, true, what);
    assert.equal(advisory.broad.compared, 1, what);
  }
});

test("equivalence: broad detects local JSON data behind a literal require", async () => {
  const declaration = "export declare const value: number;\n";
  const source = "import { value } from \"./types\";\nexport function f(x: number): number { return x + value; }\n";
  const make = value => ({
    "a.ts": source,
    "types.d.ts": declaration,
    "types.js": "exports.value = require(\"./data.json\").value;\n",
    "data.json": `{ "value": ${value} }\n`,
    "dep/package.json": `{ "main": "real.js" }`,
    "dep/real.js": "exports.value = 1;\n",
    "dep/index.js": "exports.value = 10;\n",
  });
  const base = project(make(1)), head = project(make(2));
  const files = ["a.ts", "types.d.ts", "types.js", "dep/real.js", "dep/index.js"]
    .filter(file => existsSync(join(head, file)));
  const required = await equivalence({ root: head, base, out: join(head, "eq-required"),
    signatures: sig([{ kind: "number" }]), files, imports: {}, cases: 10, broad: false });
  assert.equal(required.equivalence["a.ts::f"].state, "differ");
  const advisory = await equivalence({ root: head, base, out: join(head, "eq-broad"),
    signatures: {}, files, imports: {}, cases: 10, broad: true, broadOnly: true });
  const entry = advisory.equivalence["a.ts::f"];
  assert.equal(entry?.state, "differ");
  assert.equal(entry?.broad, true);
  assert.equal(advisory.broad.compared, 1);
});

test("equivalence: deleting a copied require target skips its advisory callers", async () => {
  const declaration = "export declare const value: number;\n";
  const source = "import { value } from \"./types\";\nexport function f(x: number): number { return x + value; }\n";
  const files = {
    "a.ts": source,
    "types.d.ts": declaration,
    "types.js": "exports.value = require(\"./dep/index.js\").value;\n",
    "dep/index.js": "exports.value = 1;\n",
  };
  const base = project(files);
  const headFiles = { ...files };
  delete headFiles["dep/index.js"];
  const head = project(headFiles);
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {}, files: Object.keys(files), imports: {}, cases: 10, broadOnly: true });
  const entry = result.equivalence["a.ts::f"];
  assert.equal(entry?.state, "skipped");
  assert.equal(entry?.broad, true);
  assert.match(entry?.reason ?? "", /cannot be resolved|no runnable implementation/);
  assert.equal(result.broad.compared, 0);
});

test("equivalence: unused and type-only declaration imports stay out of the runtime graph", async () => {
  for (const [what, firstLine] of [
    ["unused", "import { value } from \"./types\";"],
    ["type-only", "import type { value } from \"./types\";"],
  ]) {
    const text = `${firstLine}\nexport function f(x: number): number { return x + 1; }\n`;
    const files = { "a.ts": text, "types.d.ts": "export declare const value: number;\n" };
    const base = project(files), head = project(files);
    const result = await equivalence({ root: head, base, out: join(head, "eq"),
      signatures: sig([{ kind: "number" }]), files: Object.keys(files), imports: {}, cases: 10, broad: false });
    assert.equal(result.equivalence["a.ts::f"].state, "same", what);
  }
  const files = {
    "a.ts": `import "./types";\nexport function f(x: number): number { return x + 1; }\n`,
    "types.d.ts": "export declare const value: number;\n",
  };
  const base = project(files), head = project(files);
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: sig([{ kind: "number" }]), files: Object.keys(files), imports: {}, cases: 10, broad: false });
  assert.equal(result.equivalence["a.ts::f"].state, "uncomparable", "side-effect import");
  assert.match(result.equivalence["a.ts::f"].reason, /declaration file types\.d\.ts has no runnable implementation/);
});

test("equivalence: declaration runtime dependencies outside the project are unavailable", async () => {
  for (const [what, specifier, declaration, implementation, runtime] of [
    ["CommonJS", "./types", "types.d.ts", "types.js",
      "const { extra } = require(\"../outside.js\");\nexports.value = extra;\n"],
    ["ESM", "./types.mjs", "types.d.mts", "types.mjs",
      "import { extra } from \"../outside.js\";\nexport const value = extra;\n"],
  ]) {
    const files = plus => ({
      "pkg/a.ts": `import { value } from \"${specifier}\";\nexport function f(x: number): number { return typeof value === \"number\" ? x + ${plus} : x; }\n`,
      [`pkg/${declaration}`]: "export declare const value: number;\n",
      [`pkg/${implementation}`]: runtime,
      "outside.js": "exports.extra = 1;\n",
    });
    const baseRoot = project(files(2)), headRoot = project(files(1));
    const base = join(baseRoot, "pkg"), head = join(headRoot, "pkg");
    const result = await equivalence({ root: head, base, out: join(head, "eq"),
      signatures: sig([{ kind: "number" }]), files: ["a.ts", declaration, implementation], imports: {}, cases: 10, broad: false });
    assert.equal(result.equivalence["a.ts::f"].state, "uncomparable", what);
    assert.match(result.equivalence["a.ts::f"].reason, /outside the compared project/, what);
  }
});

test("equivalence: a package declaration implementation is unavailable, never executed", async () => {
  const make = plus => ({
    "a.ts": `import { value } from "dep";\nexport function f(x: number): number { return typeof value === "number" ? x + ${plus} : x; }\n`,
    "node_modules/dep/package.json": `{ "name": "dep", "version": "1.0.0", "main": "index.js", "types": "index.d.ts" }`,
    "node_modules/dep/index.d.ts": "export declare const value: number;\n",
    "node_modules/dep/index.js": "throw new Error('package code must not run');\nexports.value = 1;\n",
  });
  const base = project(make(2)), head = project(make(1));
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: sig([{ kind: "number" }]), files: ["a.ts"], imports: {}, cases: 10, broad: false });
  assert.equal(result.equivalence["a.ts::f"].state, "uncomparable");
  assert.match(result.equivalence["a.ts::f"].reason, /package code, which this comparison must not execute/);
});

test("equivalence: an unavailable declaration dependency isolates to its own comparison", async () => {
  const make = plus => ({
    "a.ts": `import { value } from "./types";\nexport function f(x: number): number { return typeof value === "number" ? x + ${plus} : x; }\n`,
    "types.d.ts": "export declare const value: number;\n",
    "z.ts": `export function z(x: number): number { return x + ${plus}; }\n`,
  });
  const base = project(make(2)), head = project(make(1));
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {
      "a.ts::f": { file: "a.ts", name: "f", params: [{ kind: "number" }], exported: true },
      "z.ts::z": { file: "z.ts", name: "z", params: [{ kind: "number" }], exported: true },
    },
    files: ["a.ts", "types.d.ts", "z.ts"], imports: {}, cases: 20, broad: false });
  assert.equal(result.equivalence["a.ts::f"].state, "uncomparable");
  assert.equal(result.equivalence["z.ts::z"].state, "differ");
});

test("equivalence: trusted effect and bignumber.js imports still run their real implementations", async () => {
  const modules = join(dirname(fileURLToPath(import.meta.url)), "node_modules");
  for (const [what, firstLine, body] of [
    ["effect", "import { Effect } from \"effect\";", "Effect.runSync(Effect.succeed(x + 1))"],
    ["bignumber.js", "import BigNumber from \"bignumber.js\";", "new BigNumber(x).plus(1).toNumber()"],
  ]) {
    const base = project({ "a.ts": "export function f(x: number): number { return x + 1; }\n" });
    const head = project({ "a.ts": `${firstLine}\nexport function f(x: number): number { return ${body}; }\n` });
    symlinkSync(modules, join(base, "node_modules"), "dir");
    symlinkSync(modules, join(head, "node_modules"), "dir");
    const result = await equivalence({ root: head, base, out: join(head, "eq"),
      signatures: sig([{ kind: "number" }]), files: ["a.ts"], imports: {}, cases: 10, broad: false });
    assert.equal(result.equivalence["a.ts::f"].state, "same", what);
  }
});


test("equivalence: a moved check is compared through its caller", async () => {
  // The medusa shape: the base has the check inline in the caller; the pull request
  // extracted it into a new target and rewrote `limit &&` as `limit !== null`.
  const base = project({
    "usage.ts": "export function overBudget(limit: number, used: number): boolean {\n"
      + "  return !!(limit && used > limit);\n}\n",
  });
  const head = project({
    "usage.ts": `import { isBudgetExceeded } from "./core";\n`
      + "export function overBudget(limit: number, used: number): boolean {\n"
      + "  return isBudgetExceeded(limit, used);\n}\n",
    "core.ts": "export function isBudgetExceeded(limit: number, used: number): boolean {\n"
      + "  return limit !== null && used > limit;\n}\n",
  });
  const signatures = { "core.ts::isBudgetExceeded": { file: "core.ts", name: "isBudgetExceeded",
    params: [{ kind: "number" }, { kind: "number" }], async: false, exported: true } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures, files: ["core.ts", "usage.ts"], imports: {}, cases: 200 });
  assert.equal(result.equivalence["core.ts::isBudgetExceeded"].state, "new");
  const caller = result.equivalence["usage.ts::overBudget"];
  assert.equal(caller.state, "differ");
  // The difference at limit = 0 must be among the reported inputs.
  assert.ok(caller.differences.some(d => d.includes("(0,")), JSON.stringify(caller.differences));
});

test("equivalence: a faithful extraction leaves the caller the same", async () => {
  const base = project({
    "usage.ts": "export function overBudget(limit: number, used: number): boolean {\n"
      + "  return !!(limit && used > limit);\n}\n",
  });
  const head = project({
    "usage.ts": `import { isBudgetExceeded } from "./core";\n`
      + "export function overBudget(limit: number, used: number): boolean {\n"
      + "  return isBudgetExceeded(limit, used);\n}\n",
    "core.ts": "export function isBudgetExceeded(limit: number, used: number): boolean {\n"
      + "  return !!(limit && used > limit);\n}\n",
  });
  const signatures = { "core.ts::isBudgetExceeded": { file: "core.ts", name: "isBudgetExceeded",
    params: [{ kind: "number" }, { kind: "number" }], async: false, exported: true } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures, files: ["core.ts", "usage.ts"], imports: {}, cases: 60 });
  assert.equal(result.equivalence["usage.ts::overBudget"].state, "same");
});

test("equivalence: a class-member caller is reported, not skipped", async () => {
  // The wrapper moved into a method (the MathBN shape): not isolatable, so the gap is
  // named instead of passing silently.
  const base = project({
    "usage.ts": "class Budget {\n  over(limit: number, used: number): boolean {\n"
      + "    return !!(limit && used > limit);\n  }\n}\nexport { Budget };\n",
  });
  const head = project({
    "usage.ts": `import { isBudgetExceeded } from "./core";\nclass Budget {\n`
      + "  over(limit: number, used: number): boolean {\n"
      + "    return isBudgetExceeded(limit, used);\n  }\n}\nexport { Budget };\n",
    "core.ts": "export function isBudgetExceeded(limit: number, used: number): boolean {\n"
      + "  return limit !== null && used > limit;\n}\n",
  });
  const signatures = { "core.ts::isBudgetExceeded": { file: "core.ts", name: "isBudgetExceeded",
    params: [{ kind: "number" }, { kind: "number" }], async: false, exported: true } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures, files: ["core.ts", "usage.ts"], imports: {}, cases: 60 });
  const caller = result.equivalence["usage.ts::Budget#over"];
  assert.equal(caller.state, "uncomparable");
  assert.match(caller.reason, /class member/);
});

test("equivalence: a caller that is itself new is not compared", async () => {
  const base = project({ "a.ts": "export function f(x: number): number { return x; }\n" });
  const head = project({
    "a.ts": `import { g } from "./core";\n`
      + "export function f(x: number): number { return x; }\n"
      + "export function caller(x: number): number { return g(x); }\n",
    "core.ts": "export function g(x: number): number { return x + 1; }\n",
  });
  const signatures = { "core.ts::g": { file: "core.ts", name: "g",
    params: [{ kind: "number" }], async: false, exported: true } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures, files: ["core.ts", "a.ts"], imports: {}, cases: 60 });
  assert.equal(result.equivalence["core.ts::g"].state, "new");
  assert.equal(result.equivalence["a.ts::caller"], undefined);
});

test("equivalence: an aliased import caller is compared", async () => {
  const base = project({
    "usage.ts": "export function overBudget(limit: number, used: number): boolean {\n"
      + "  return !!(limit && used > limit);\n}\n",
  });
  const head = project({
    "usage.ts": `import { isBudgetExceeded as exceeded } from "./core";\n`
      + "export function overBudget(limit: number, used: number): boolean {\n"
      + "  return exceeded(limit, used);\n}\n",
    "core.ts": "export function isBudgetExceeded(limit: number, used: number): boolean {\n"
      + "  return limit !== null && used > limit;\n}\n",
  });
  const signatures = { "core.ts::isBudgetExceeded": { file: "core.ts", name: "isBudgetExceeded",
    params: [{ kind: "number" }, { kind: "number" }], async: false, exported: true } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures, files: ["core.ts", "usage.ts"], imports: {}, cases: 200 });
  assert.equal(result.equivalence["usage.ts::overBudget"].state, "differ");
});

test("equivalence: a namespace or barrel import caller is compared", async () => {
  const base = project({
    "usage.ts": "export function overBudget(limit: number, used: number): boolean {\n"
      + "  return !!(limit && used > limit);\n}\n",
  });
  const head = project({
    "index.ts": 'export * from "./core";\n',
    "usage.ts": `import * as core from "./index";\n`
      + "export function overBudget(limit: number, used: number): boolean {\n"
      + "  return core.isBudgetExceeded(limit, used);\n}\n",
    "core.ts": "export function isBudgetExceeded(limit: number, used: number): boolean {\n"
      + "  return limit !== null && used > limit;\n}\n",
  });
  const signatures = { "core.ts::isBudgetExceeded": { file: "core.ts", name: "isBudgetExceeded",
    params: [{ kind: "number" }, { kind: "number" }], async: false, exported: true } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures, files: ["index.ts", "core.ts", "usage.ts"], imports: {}, cases: 200 });
  assert.equal(result.equivalence["usage.ts::overBudget"].state, "differ");
});

test("equivalence: a caller outside the package is reported, not skipped", async () => {
  const repo = project({
    "pkg/usage.ts": "export function overBudget(limit: number, used: number): boolean {\n"
      + "  return !!(limit && used > limit);\n}\n",
    "app/usage.ts": "export function overBudget(limit: number, used: number): boolean {\n"
      + "  return !!(limit && used > limit);\n}\n",
  });
  const head = project({
    "pkg/core.ts": "export function isBudgetExceeded(limit: number, used: number): boolean {\n"
      + "  return limit !== null && used > limit;\n}\n",
    "app/usage.ts": `import { isBudgetExceeded } from "../pkg/core";\n`
      + "export function overBudget(limit: number, used: number): boolean {\n"
      + "  return isBudgetExceeded(limit, used);\n}\n",
  });
  const signatures = { "core.ts::isBudgetExceeded": { file: "core.ts", name: "isBudgetExceeded",
    params: [{ kind: "number" }, { kind: "number" }], async: false, exported: true } };
  const result = await equivalence({ root: join(head, "pkg"), repository: head,
    base: join(repo, "pkg"), baseRepository: repo, out: join(head, "eq"),
    signatures, files: ["core.ts"], imports: {}, cases: 60 });
  const caller = result.equivalence["app/usage.ts::overBudget"];
  assert.equal(caller.state, "uncomparable");
  assert.match(caller.reason, /outside the package/);
});

test("equivalence: a caller with an array parameter gets array inputs", async () => {
  const base = project({
    "usage.ts": "export function overBudget(limits: number[], used: number): boolean {\n"
      + "  return limits.every(l => used > l);\n}\n",
  });
  const head = project({
    "usage.ts": `import { exceeded } from "./core";\n`
      + "export function overBudget(limits: number[], used: number): boolean {\n"
      + "  return limits.every(l => exceeded(used, l));\n}\n",
    "core.ts": "export function exceeded(used: number, l: number): boolean {\n  return used > l;\n}\n",
  });
  const signatures = { "core.ts::exceeded": { file: "core.ts", name: "exceeded",
    params: [{ kind: "number" }, { kind: "number" }], async: false, exported: true } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures, files: ["core.ts", "usage.ts"], imports: {}, cases: 60 });
  // same behaviour — and the inputs are real arrays, so a throw-every-time
  // comparison can't hide a change.
  assert.equal(result.equivalence["usage.ts::overBudget"].state, "same");
});

test("equivalence: a caller returning a promise without async is still compared", async () => {
  const base = project({
    "usage.ts": "export function overBudget(limit: number, used: number): Promise<boolean> {\n"
      + "  return Promise.resolve(!!(limit && used > limit));\n}\n",
  });
  const head = project({
    "usage.ts": `import { isBudgetExceeded } from "./core";\n`
      + "export function overBudget(limit: number, used: number): Promise<boolean> {\n"
      + "  return Promise.resolve(isBudgetExceeded(limit, used));\n}\n",
    "core.ts": "export function isBudgetExceeded(limit: number, used: number): boolean {\n"
      + "  return limit !== null && used > limit;\n}\n",
  });
  const signatures = { "core.ts::isBudgetExceeded": { file: "core.ts", name: "isBudgetExceeded",
    params: [{ kind: "number" }, { kind: "number" }], async: false, exported: true } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures, files: ["core.ts", "usage.ts"], imports: {}, cases: 200 });
  assert.equal(result.equivalence["usage.ts::overBudget"].state, "differ");
});

test("equivalence: an `export * as` barrel does not abort the caller scan", async () => {
  const base = project({
    "usage.ts": "export function overBudget(limit: number, used: number): boolean {\n"
      + "  return !!(limit && used > limit);\n}\n",
  });
  const head = project({
    "index.ts": 'export * as core from "./core";\n',
    "usage.ts": `import { core } from "./index";\n`
      + "export function overBudget(limit: number, used: number): boolean {\n"
      + "  return core.isBudgetExceeded(limit, used);\n}\n",
    "core.ts": "export function isBudgetExceeded(limit: number, used: number): boolean {\n"
      + "  return limit !== null && used > limit;\n}\n",
  });
  const signatures = { "core.ts::isBudgetExceeded": { file: "core.ts", name: "isBudgetExceeded",
    params: [{ kind: "number" }, { kind: "number" }], async: false, exported: true } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures, files: ["index.ts", "core.ts", "usage.ts"], imports: {}, cases: 200 });
  assert.equal(result.equivalence["usage.ts::overBudget"].state, "differ");
});

test("equivalence: a namespace import's other members are not callers", async () => {
  const base = project({
    "usage.ts": "export function overBudget(limit: number, used: number): boolean {\n"
      + "  return !!(limit && used > limit);\n}\n",
  });
  const head = project({
    "index.ts": 'export * as core from "./core";\n',
    "usage.ts": `import { core } from "./index";\n`
      + "export function overBudget(limit: number, used: number): boolean {\n"
      + "  return !!(limit && core.helper(used));\n}\n",
    "core.ts": "export function isBudgetExceeded(limit: number, used: number): boolean {\n"
      + "  return limit !== null && used > limit;\n}\n"
      + "export function helper(used: number): boolean { return used > 0; }\n",
  });
  const signatures = { "core.ts::isBudgetExceeded": { file: "core.ts", name: "isBudgetExceeded",
    params: [{ kind: "number" }, { kind: "number" }], async: false, exported: true } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures, files: ["index.ts", "core.ts", "usage.ts"], imports: {}, cases: 40 });
  // Not a caller of the new target — but its module changed and the broad layer
  // reports the real difference, with no `for` naming a caller.
  const entry = result.equivalence["usage.ts::overBudget"];
  assert.equal(entry.state, "differ");
  assert.equal(entry.broad, true);
  assert.equal(entry.for, undefined);
});

test("equivalence: a `T | undefined` caller gets optional inputs", async () => {
  const base = project({
    "usage.ts": "export function label(prefix: string | undefined): string {\n"
      + "  return (prefix ?? \"none\") + \"!\";\n}\n",
  });
  const head = project({
    "usage.ts": `import { tagged } from "./core";\n`
      + "export function label(prefix: string | undefined): string {\n"
      + "  return tagged(prefix) + \"!\";\n}\n",
    "core.ts": "export function tagged(prefix: string | undefined): string {\n"
      + "  return prefix ?? \"none\";\n}\n",
  });
  const signatures = { "core.ts::tagged": { file: "core.ts", name: "tagged",
    params: [{ kind: "optional", nothing: "undefined", inner: { kind: "string" } }],
    async: false, exported: true } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures, files: ["core.ts", "usage.ts"], imports: {}, cases: 60 });
  assert.equal(result.equivalence["usage.ts::label"].state, "same");
});

test("equivalence: wrapping a result in a promise is a difference", async () => {
  const base = project({
    "usage.ts": "export function overBudget(limit: number, used: number): boolean {\n"
      + "  return !!(limit && used > limit);\n}\n",
  });
  const head = project({
    "usage.ts": `import { isBudgetExceeded } from "./core";\n`
      + "export function overBudget(limit: number, used: number) {\n"
      + "  return Promise.resolve(isBudgetExceeded(limit, used));\n}\n",
    "core.ts": "export function isBudgetExceeded(limit: number, used: number): boolean {\n"
      + "  return limit !== null && used > limit;\n}\n",
  });
  const signatures = { "core.ts::isBudgetExceeded": { file: "core.ts", name: "isBudgetExceeded",
    params: [{ kind: "number" }, { kind: "number" }], async: false, exported: true } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures, files: ["core.ts", "usage.ts"], imports: {}, cases: 40 });
  const caller = result.equivalence["usage.ts::overBudget"];
  assert.equal(caller.state, "differ");
  assert.match(caller.differences[0], /returned .* resolved|resolved .* returned/s);
});

test("equivalence: a caller-name collision is reported, not overwritten", async () => {
  const repo = project({
    "pkg/usage.ts": "export function f(limit: number, used: number): boolean {\n"
      + "  return !!(limit && used > limit);\n}\n",
    "usage.ts": "export function f(limit: number, used: number): boolean {\n"
      + "  return !!(limit && used > limit);\n}\n",
  });
  const head = project({
    "pkg/core.ts": "export function isBudgetExceeded(limit: number, used: number): boolean {\n"
      + "  return limit !== null && used > limit;\n}\n",
    "pkg/usage.ts": `import { isBudgetExceeded } from "./core";\n`
      + "export function f(limit: number, used: number): boolean {\n"
      + "  return isBudgetExceeded(limit, used);\n}\n",
    "usage.ts": `import { isBudgetExceeded } from "./pkg/core";\n`
      + "export function f(limit: number, used: number): boolean {\n"
      + "  return isBudgetExceeded(limit, used);\n}\n",
  });
  const signatures = { "core.ts::isBudgetExceeded": { file: "core.ts", name: "isBudgetExceeded",
    params: [{ kind: "number" }, { kind: "number" }], async: false, exported: true } };
  const result = await equivalence({ root: join(head, "pkg"), repository: head,
    base: join(repo, "pkg"), baseRepository: repo, out: join(head, "eq"),
    signatures, files: ["core.ts", "usage.ts"], imports: {}, cases: 40 });
  const caller = result.equivalence["usage.ts::f"];
  // The key can only carry one of the two `f`s — whichever wins, the entry must
  // not read as a clean comparison of the other.
  assert.ok(caller.state === "differ"
    || (caller.state === "uncomparable" && /another function is already reported/.test(caller.reason)),
    `unexpected state: ${JSON.stringify(caller)}`);
});

test("equivalence: a private caller named toString still gets compared", async () => {
  const base = project({
    "usage.ts": "function toString(limit: number, used: number): boolean {\n"
      + "  return !!(limit && used > limit);\n}\n"
      + "export function report(limit: number, used: number): boolean { return toString(limit, used); }\n",
  });
  const head = project({
    "usage.ts": `import { isBudgetExceeded } from "./core";\n`
      + "function toString(limit: number, used: number): boolean {\n"
      + "  return isBudgetExceeded(limit, used);\n}\n"
      + "export function report(limit: number, used: number): boolean { return toString(limit, used); }\n",
    "core.ts": "export function isBudgetExceeded(limit: number, used: number): boolean {\n"
      + "  return limit !== null && used > limit;\n}\n",
  });
  const signatures = { "core.ts::isBudgetExceeded": { file: "core.ts", name: "isBudgetExceeded",
    params: [{ kind: "number" }, { kind: "number" }], async: false, exported: true } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures, files: ["core.ts", "usage.ts"], imports: {}, cases: 60 });
  assert.equal(result.equivalence["usage.ts::toString"].state, "differ");
});

test("equivalence: a default-exported caller still gets compared", async () => {
  const base = project({
    "usage.ts": "export default function report(limit: number, used: number): boolean {\n"
      + "  return !!(limit && used > limit);\n}\n",
  });
  const head = project({
    "usage.ts": `import { isBudgetExceeded } from "./core";\n`
      + "export default function report(limit: number, used: number): boolean {\n"
      + "  return isBudgetExceeded(limit, used);\n}\n",
    "core.ts": "export function isBudgetExceeded(limit: number, used: number): boolean {\n"
      + "  return limit !== null && used > limit;\n}\n",
  });
  const signatures = { "core.ts::isBudgetExceeded": { file: "core.ts", name: "isBudgetExceeded",
    params: [{ kind: "number" }, { kind: "number" }], async: false, exported: true } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures, files: ["core.ts", "usage.ts"], imports: {}, cases: 60 });
  assert.equal(result.equivalence["usage.ts::report"].state, "differ");
});

test("equivalence: an export named then does not stall the module load", async () => {
  const body = "export function then(limit: number, used: number): boolean { return used > limit; }\n";
  const base = project({ "a.ts": body }), head = project({ "a.ts": body });
  const signatures = { "a.ts::then": { file: "a.ts", name: "then",
    params: [{ kind: "number" }, { kind: "number" }], async: false, exported: true } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures, files: ["a.ts"], imports: {}, cases: 10 });
  assert.equal(result.equivalence["a.ts::then"].state, "same");
});

test("equivalence: an unchanged member caller is reported when the emit differs", async () => {
  const base = project({
    "usage.ts": "function helper(x: number): number { return x + 1; }\n"
      + "export class C {\n  static m(x: number): number { return helper(x); }\n}\n",
  });
  const head = project({
    "usage.ts": `import { helper } from "./core";\n`
      + "export class C {\n  static m(x: number): number { return helper(x); }\n}\n",
    "core.ts": "export function helper(x: number): number { return x + 1; }\n",
  });
  const signatures = { "core.ts::helper": { file: "core.ts", name: "helper",
    params: [{ kind: "number" }], async: false, exported: true } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures, files: ["core.ts", "usage.ts"], imports: {}, cases: 10 });
  const caller = result.equivalence["usage.ts::C#m"];
  assert.equal(caller.state, "uncomparable");
  assert.match(caller.reason, /class member/);
});

test("equivalence: an unchanged caller still catches a changed callee", async () => {
  const base = project({
    "usage.ts": "function helper(x: number): number { return x + 1; }\n"
      + "export function f(x: number): number { return helper(x); }\n",
  });
  const head = project({
    "usage.ts": `import { helper } from "./core";\n`
      + "export function f(x: number): number { return helper(x); }\n",
    "core.ts": "export function helper(x: number): number { return x + 2; }\n",
  });
  const signatures = { "core.ts::helper": { file: "core.ts", name: "helper",
    params: [{ kind: "number" }], async: false, exported: true } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures, files: ["core.ts", "usage.ts"], imports: {}, cases: 10 });
  assert.equal(result.equivalence["usage.ts::f"].state, "differ");
});

test("equivalence: a parameter shadowing the target name is not a caller", async () => {
  const base = project({
    "usage.ts": "function helper(x: number): number { return x + 1; }\n"
      + "export class C {\n  static m(helper: number): number { return helper; }\n}\n",
  });
  const head = project({
    "usage.ts": `import { helper } from "./core";\n`
      + "export class C {\n  static m(helper: number): number { return helper; }\n}\n",
    "core.ts": "export function helper(x: number): number { return x + 1; }\n",
  });
  const signatures = { "core.ts::helper": { file: "core.ts", name: "helper",
    params: [{ kind: "number" }], async: false, exported: true } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures, files: ["core.ts", "usage.ts"], imports: {}, cases: 10 });
  assert.ok(!("usage.ts::C#m" in result.equivalence), JSON.stringify(result.equivalence));
});

test("equivalence: a namespace call is still a caller beside a same-named parameter", async () => {
  const base = project({
    "usage.ts": "function fee(x: number): number { return x + 1; }\n"
      + "export function f(fee: number): number { return fee * 2; }\n",
  });
  const head = project({
    "usage.ts": `import * as ns from "./core";\n`
      + "export function f(fee: number): number { return ns.fee(fee); }\n",
    "core.ts": "export function fee(x: number): number { return x + 1; }\n",
  });
  const signatures = { "core.ts::fee": { file: "core.ts", name: "fee",
    params: [{ kind: "number" }], async: false, exported: true } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures, files: ["core.ts", "usage.ts"], imports: {}, cases: 10 });
  assert.equal(result.equivalence["usage.ts::f"].state, "differ");
});

test("equivalence: a sibling-block local does not shadow an outer use", async () => {
  const base = project({
    "usage.ts": "function helper(x: number): number { return x + 1; }\n"
      + "export function f(x: number): number { const r = helper(x); { const helper = 3; void helper; } return r; }\n",
  });
  const head = project({
    "usage.ts": `import { helper } from "./core";\n`
      + "export function f(x: number): number { const r = helper(x); { const helper = 3; void helper; } return r; }\n",
    "core.ts": "export function helper(x: number): number { return x + 1; }\n",
  });
  const signatures = { "core.ts::helper": { file: "core.ts", name: "helper",
    params: [{ kind: "number" }], async: false, exported: true } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures, files: ["core.ts", "usage.ts"], imports: {}, cases: 10 });
  assert.equal(result.equivalence["usage.ts::f"].state, "same");
});

test("callersOf: a computed member name is outside the method's parameter scope", () => {
  const dir = project({
    "core.ts": "export function helper(x: number): number { return x + 1; }\n",
    "usage.ts": `import * as ns from "./core";\n`
      + "export class C {\n  [ns.helper](ns: number): number { return ns; }\n}\n",
  });
  const found = callersOf(dir, dir, "core.ts", "helper", (spec, from) =>
    spec.startsWith(".") ? realpathSync(join(from, "..", spec + ".ts")) : undefined);
  assert.deepEqual(found.map(c => `${c.file}::${c.name}`), ["usage.ts::C#[ns.helper]"]);
});

test("equivalence: a var inside a class static block stays inside it", async () => {
  const base = project({
    "usage.ts": "function helper(x: number): number { return x + 1; }\n"
      + "export function f(x: number): number { class Inner { static { var helper = 0; void helper; } } return helper(x); }\n",
  });
  const head = project({
    "usage.ts": `import { helper } from "./core";\n`
      + "export function f(x: number): number { class Inner { static { var helper = 0; void helper; } } return helper(x); }\n",
    "core.ts": "export function helper(x: number): number { return x + 1; }\n",
  });
  const signatures = { "core.ts::helper": { file: "core.ts", name: "helper",
    params: [{ kind: "number" }], async: false, exported: true } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures, files: ["core.ts", "usage.ts"], imports: {}, cases: 10 });
  assert.equal(result.equivalence["usage.ts::f"].state, "same");
});

test("equivalence: a later block binding shadows a closure's earlier reference", async () => {
  const base = project({
    "usage.ts": "function helper(x: number): number { return x + 1; }\n"
      + "export function f(x: number): number { const g = () => helper(x); let helper = (n: number) => n; return g(); }\n",
  });
  const head = project({
    "usage.ts": `import { helper } from "./core";\n`
      + "export function f(x: number): number { const g = () => helper(x); let helper = (n: number) => n; return g(); }\n",
    "core.ts": "export function helper(x: number): number { return x + 1; }\n",
  });
  const signatures = { "core.ts::helper": { file: "core.ts", name: "helper",
    params: [{ kind: "number" }], async: false, exported: true } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures, files: ["core.ts", "usage.ts"], imports: {}, cases: 10 });
  assert.ok(!("usage.ts::f" in result.equivalence), JSON.stringify(result.equivalence));
});

test("equivalence: a named function expression's recursion is not a caller", async () => {
  const base = project({
    "usage.ts": "function helper(x: number): number { return x + 1; }\n"
      + "export const g = function helper(n: number): number { return n ? helper(n - 1) : 0; };\n",
  });
  const head = project({
    "usage.ts": `import { helper } from "./core";\n`
      + "export const g = function helper(n: number): number { return n ? helper(n - 1) : 0; };\n",
    "core.ts": "export function helper(x: number): number { return x + 1; }\n",
  });
  const signatures = { "core.ts::helper": { file: "core.ts", name: "helper",
    params: [{ kind: "number" }], async: false, exported: true } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures, files: ["core.ts", "usage.ts"], imports: {}, cases: 10 });
  assert.ok(!("usage.ts::g" in result.equivalence), JSON.stringify(result.equivalence));
});

test("equivalence: a var in a static block binds inside the block", async () => {
  const base = project({
    "usage.ts": "function helper(x: number): number { return x + 1; }\n"
      + "export class C {\n  static m(x: number): number { class Inner { static { { var helper = 0; } void helper; } } return x; }\n}\n",
  });
  const head = project({
    "usage.ts": `import { helper } from "./core";\n`
      + "export class C {\n  static m(x: number): number { class Inner { static { { var helper = 0; } void helper; } } return x; }\n}\n",
    "core.ts": "export function helper(x: number): number { return x + 1; }\n",
  });
  const signatures = { "core.ts::helper": { file: "core.ts", name: "helper",
    params: [{ kind: "number" }], async: false, exported: true } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures, files: ["core.ts", "usage.ts"], imports: {}, cases: 10 });
  assert.ok(!("usage.ts::C#m" in result.equivalence), JSON.stringify(result.equivalence));
});

test("equivalence: a using binding stays inside its block", async () => {
  const base = project({
    "usage.ts": "function helper(x: number): number { return x + 1; }\n"
      + "export function f(x: number): number { { using helper = { [Symbol.dispose]() {} }; void helper; } return helper(x); }\n",
  });
  const head = project({
    "usage.ts": `import { helper } from "./core";\n`
      + "export function f(x: number): number { { using helper = { [Symbol.dispose]() {} }; void helper; } return helper(x); }\n",
    "core.ts": "export function helper(x: number): number { return x + 1; }\n",
  });
  const signatures = { "core.ts::helper": { file: "core.ts", name: "helper",
    params: [{ kind: "number" }], async: false, exported: true } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures, files: ["core.ts", "usage.ts"], imports: {}, cases: 10 });
  // The caller is detected — the module-level `helper` is what `helper(x)` names
  // here, the block-scoped `using` notwithstanding.
  assert.ok("usage.ts::f" in result.equivalence, JSON.stringify(result.equivalence));
});

test("equivalence: an empty emit on both sides is not proof", async () => {
  const body = "export function f(): number { return missing(); }\n";
  const base = project({ "a.ts": body }), head = project({ "a.ts": body });
  const signatures = { "a.ts::f": { file: "a.ts", name: "f",
    params: [], async: false, exported: true } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures, files: ["a.ts"], imports: {}, cases: 10 });
  assert.equal(result.equivalence["a.ts::f"].state, "uncomparable");
});

test("equivalence: an export alias does not mask a private target", async () => {
  const base = project({
    "a.ts": "function helper(x: number): number { return x + 1; }\n"
      + "function other(x: number): number { return x; }\n"
      + "export { other as helper };\n",
  });
  const head = project({
    "a.ts": "function helper(x: number): number { return x + 2; }\n"
      + "function other(x: number): number { return x; }\n"
      + "export { other as helper };\n",
  });
  const signatures = { "a.ts::helper": { file: "a.ts", name: "helper",
    params: [{ kind: "number" }], async: false, exported: true } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures, files: ["a.ts"], imports: {}, cases: 10 });
  assert.equal(result.equivalence["a.ts::helper"].state, "differ");
});

test("equivalence: a recursive input type still gets compared", async () => {
  const body = "export function depth(n: { next?: unknown }): number { return n.next ? 1 : 0; }\n";
  const base = project({ "a.ts": body }), head = project({ "a.ts": body });
  const node = { kind: "record", lean: "Node", fields: [{ name: "next", type: { kind: "optional", nothing: "undefined", inner: { kind: "recursive", lean: "Node" } } }] };
  const signatures = { "a.ts::depth": { file: "a.ts", name: "depth", params: [node], async: false, exported: true } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures, files: ["a.ts"], imports: {}, cases: 10 });
  assert.equal(result.equivalence["a.ts::depth"].state, "same");
});

test("equivalence: awaiting a handle does not hang the comparison", async () => {
  // `await db` probes `then` on the stand-in: fabricated, it would be a promise that never settles.
  const body = "export async function f(db: any): Promise<number> { const x = await db; return x === undefined ? 1 : 0; }\n";
  const base = project({ "a.ts": body }), head = project({ "a.ts": body });
  const signatures = { "a.ts::f": { file: "a.ts", name: "f",
    params: [{ kind: "handle", name: "Db" }], result: { kind: "number" }, exported: true, async: true } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures, files: ["a.ts"], imports: {}, cases: 10, effects: [] });
  assert.equal(result.equivalence["a.ts::f"].state, "same");
});

test("equivalence: an effect call the pull request dropped still shows in the trace", async () => {
  // The call sits in a try/catch, so on the base it throws silently — only the trace can tell.
  const base = project({ "a.ts": `export async function f(db: any): Promise<string> {
  try { await db.audit("x"); } catch { }
  return "ok";
}\n` });
  const head = project({ "a.ts": `export async function f(db: any): Promise<string> { return "ok"; }\n` });
  const signatures = { "a.ts::f": { file: "a.ts", name: "f",
    params: [{ kind: "handle", name: "Db" }], result: { kind: "string" }, exported: true, async: true } };
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures, files: ["a.ts"], imports: {}, cases: 10, effects: [] });
  assert.equal(result.equivalence["a.ts::f"].state, "differ");
});

test("a method call on a missing index receiver throws, like the model's .panic", async () => {
  // `""[0]` is `undefined`: `.toUpperCase()` throws a TypeError in Node, which
  // the translated `Js.unwrapPanic` reports as `.panic` — `Js.agree` counts it.
  const dir = project({ "a.ts": `export function f(s: string): string { return s[0].toUpperCase(); }` });
  const reasons = compile(dir, ["a.ts"], {}, join(dir, "out"), [], { "a.ts": ["f"] });
  assert.deepEqual(reasons, {});
  const mod = await import(pathToFileURL(join(dir, "out/a.mjs")));
  assert.equal(mod.f("ok"), "O");
  assert.throws(() => mod.f(""), TypeError);
});

test("a ?? fallback on an absent index-signature key returns the fallback", async () => {
  // `m.missing` types as `number` but is `undefined` at runtime: the emitted
  // `Js.recGet` Option takes the `none` arm, like Node takes the fallback.
  const dir = project({ "a.ts": `export function f(m: Record<string, number>): number { return m.missing ?? 0; }` });
  const reasons = compile(dir, ["a.ts"], {}, join(dir, "out"), [], { "a.ts": ["f"] });
  assert.deepEqual(reasons, {});
  const mod = await import(pathToFileURL(join(dir, "out/a.mjs")));
  assert.equal(mod.f({}), 0);
  assert.equal(mod.f({ missing: 7 }), 7);
});

// Pilot regression: remeda — a `.ts` file's generic arrow `<T>(xs) => ...` was
// parsed as TSX (no file name reached the transpiler), became a React element,
// and isolation reported the type parameter as undeclared.
test("pilot: a generic arrow in a .ts file is not parsed as JSX", () => {
  const dir = project({
    "chunk.ts": `export const chunkCore = <T>(data: readonly T[], size: number): T[][] => {
  const out: T[][] = [];
  for (let i = 0; i + size <= data.length; i += size) out.push(data.slice(i, i + size) as T[]);
  return out;
};
`,
  });
  const reasons = compile(dir, ["chunk.ts"], {}, join(dir, "out"), [], { "chunk.ts": ["chunkCore"] });
  assert.deepEqual(reasons, {});
  const emitted = readFileSync(join(dir, "out/chunk.mjs"), "utf8");
  assert.ok(emitted.includes("chunkCore"), emitted);
  assert.ok(!emitted.includes("React"), emitted);
});

test("a .tsx file still parses as JSX", () => {
  const dir = project({
    "view.tsx": `const React = { createElement: (...args: unknown[]): unknown => args };
export const view = (n: number): unknown => <div>{n}</div>;
`,
  });
  const reasons = compile(dir, ["view.tsx"], {}, join(dir, "out"), [], { "view.tsx": ["view"] });
  assert.deepEqual(reasons, {});
  assert.ok(readFileSync(join(dir, "out/view.mjs"), "utf8").includes("React.createElement"));
});

// Pilot regression: t3code — one constant imported through a workspace barrel
// whose other re-exports crash at load. Only the constant's own chain may load.
test("pilot: a constant through a barrel does not load the barrel's other re-exports", async () => {
  const dir = project({
    "shared/index.ts": `export * from "./consts";
export * from "./schema";
`,
    "shared/consts.ts": `export const LIMIT: number = 3;
`,
    "shared/schema.ts": `const boom: number = (() => { throw new Error("schema init"); })();
export const schema: number = boom;
`,
    "app/gate.ts": `import { LIMIT } from "../shared/index";
export function gate(v: number): number { return v >= LIMIT ? 1 : 0; }
`,
  });
  const imports = {
    "app/gate.ts": { "../shared/index": join(dir, "shared/index.ts") },
    "shared/index.ts": { "./consts": join(dir, "shared/consts.ts"), "./schema": join(dir, "shared/schema.ts") },
  };
  const files = ["app/gate.ts", "shared/index.ts", "shared/consts.ts", "shared/schema.ts"];
  const reasons = compile(dir, files, imports, join(dir, "out"), [], { "app/gate.ts": ["gate"] });
  assert.deepEqual(reasons, {});
  const barrel = readFileSync(join(dir, "out/shared/index.mjs"), "utf8");
  assert.ok(!barrel.includes("schema"), barrel);
  const { gate } = await import(join(dir, "out/app/gate.mjs"));
  assert.equal(gate(5), 1);
});

test("pilot: a named re-export through a barrel resolves to the provider", async () => {
  const dir = project({
    "shared/index.ts": `export { LIMIT as CAP } from "./consts";
export { schema } from "./schema";
`,
    "shared/consts.ts": `export const LIMIT: number = 4;
`,
    "shared/schema.ts": `const boom: number = (() => { throw new Error("schema init"); })();
export const schema: number = boom;
`,
    "app/gate.ts": `import { CAP } from "../shared/index";
export function gate(v: number): number { return v >= CAP ? 1 : 0; }
`,
  });
  const imports = {
    "app/gate.ts": { "../shared/index": join(dir, "shared/index.ts") },
    "shared/index.ts": { "./consts": join(dir, "shared/consts.ts"), "./schema": join(dir, "shared/schema.ts") },
  };
  const files = ["app/gate.ts", "shared/index.ts", "shared/consts.ts", "shared/schema.ts"];
  const reasons = compile(dir, files, imports, join(dir, "out"), [], { "app/gate.ts": ["gate"] });
  assert.deepEqual(reasons, {});
  const { gate } = await import(join(dir, "out/app/gate.mjs"));
  assert.equal(gate(5), 1);
});

// Correlated generation: hypotheses like `a.type = b.type` are satisfiable —
// values of one kind generated earlier in a case are sometimes reused.
test("generator reuses leaf values within a case so equated fields can match", () => {
  const type = {
    kind: "record", lean: "R",
    fields: [
      { name: "a", type: { kind: "record", lean: "E", fields: [{ name: "type", type: { kind: "string" } }] } },
      { name: "b", type: { kind: "record", lean: "E", fields: [{ name: "type", type: { kind: "string" } }] } },
    ],
  };
  const matches = [...Array(40).keys()].filter(s => {
    const v = generator(s)(type);
    return v.a.type === v.b.type;
  }).length;
  assert.ok(matches >= 4, `only ${matches}/40 cases had equal type fields`);
});

test("generator small mode emits boundary shapes", () => {
  const empty = [...Array(10).keys()].map(s => generator(s, {}, true)({ kind: "array", item: { kind: "number" } }));
  assert.ok(empty.some(v => v.length === 0));
  const numbers = [...Array(20).keys()].map(s => generator(s, {}, true)({ kind: "number" }));
  assert.ok(numbers.every(n => [0, 1, -1, 2].includes(n)), numbers.join());
  assert.deepEqual([0, 1, 2, 3].map(s => generator(s, {}, true)({ kind: "number" })), [0, 1, -1, 2]);
  assert.deepEqual([0, 1].map(s => generator(s, {}, true)({ kind: "boolean" })), [true, false]);
});

test("a grouped import is pruned to the names kept code reads", async () => {
  const dir = project({
    "b.ts": `export function helper(x: number): number { return x + 1; }
export function other(x: number): number { return x - 1; }
`,
    "a.ts": `import { helper, other } from "./b";
export function t(x: number): number { return helper(x); }
export function u(x: number): number { return other(x); }
` });
  const reasons = compile(dir, ["a.ts", "b.ts"], { "a.ts": { "./b": join(dir, "b.ts") } }, join(dir, "out"), [],
    { "a.ts": ["t"] });
  assert.deepEqual(reasons, {});
  const emitted = readFileSync(join(dir, "out/a.mjs"), "utf8");
  assert.ok(!emitted.includes("other"), emitted);
  const { t } = await import(join(dir, "out/a.mjs"));
  assert.equal(t(1), 2);
});

test("a grouped re-export is pruned the same way", async () => {
  const dir = project({
    "b.ts": `export function helper(x: number): number { return x + 1; }
export function other(x: number): number { return x - 1; }
`,
    "index.ts": `export { helper, other } from "./b";
`,
    "a.ts": `import { helper } from "./index";
export function t(x: number): number { return helper(x); }
` });
  const imports = {
    "a.ts": { "./index": join(dir, "index.ts") },
    "index.ts": { "./b": join(dir, "b.ts") },
  };
  const reasons = compile(dir, ["a.ts", "index.ts", "b.ts"], imports, join(dir, "out"), [], { "a.ts": ["t"] });
  assert.deepEqual(reasons, {});
  const { t } = await import(join(dir, "out/a.mjs"));
  assert.equal(t(1), 2);
});

test("a namespace re-export in the barrel neither crashes nor loads when unused", async () => {
  const dir = project({
    "shared/index.ts": `export * as schema from "./schema";
export { LIMIT } from "./consts";
`,
    "shared/consts.ts": `export const LIMIT: number = 3;
`,
    "shared/schema.ts": `const boom: number = (() => { throw new Error("schema init"); })();
export const schema: number = boom;
`,
    "app/gate.ts": `import { LIMIT } from "../shared/index";
export function gate(v: number): number { return v >= LIMIT ? 1 : 0; }
`,
  });
  const imports = {
    "app/gate.ts": { "../shared/index": join(dir, "shared/index.ts") },
    "shared/index.ts": { "./consts": join(dir, "shared/consts.ts"), "./schema": join(dir, "shared/schema.ts") },
  };
  const files = ["app/gate.ts", "shared/index.ts", "shared/consts.ts", "shared/schema.ts"];
  const reasons = compile(dir, files, imports, join(dir, "out"), [], { "app/gate.ts": ["gate"] });
  assert.deepEqual(reasons, {});
  const { gate } = await import(join(dir, "out/app/gate.mjs"));
  assert.equal(gate(5), 1);
});

test("a namespace import reaches a star-exported name", async () => {
  const dir = project({
    "leaf.ts": `export function deep(x: number): number { return x * 2; }
`,
    "index.ts": `export * from "./leaf";
export const LOCAL: number = 1;
`,
    "a.ts": `import * as ns from "./index";
export function t(x: number): number { return ns.deep(x); }
` });
  const imports = {
    "a.ts": { "./index": join(dir, "index.ts") },
    "index.ts": { "./leaf": join(dir, "leaf.ts") },
  };
  const reasons = compile(dir, ["a.ts", "index.ts", "leaf.ts"], imports, join(dir, "out"), [], { "a.ts": ["t"] });
  assert.deepEqual(reasons, {});
  const { t } = await import(join(dir, "out/a.mjs"));
  assert.equal(t(3), 6);
});

test("an import used outside a shadowing block survives", async () => {
  const dir = project({
    "b.ts": `export function helper(x: number): number { return x + 1; }
`,
    "a.ts": `import { helper, other } from "./b";
export function t(x: number): number {
  const y = helper(x);
  if (x > 0) { const helper = (z: number): number => z; helper(0); }
  return y;
}
` });
  const reasons = compile(dir, ["a.ts", "b.ts"], { "a.ts": { "./b": join(dir, "b.ts") } }, join(dir, "out"), [],
    { "a.ts": ["t"] });
  assert.deepEqual(reasons, {});
  const { t } = await import(join(dir, "out/a.mjs"));
  assert.equal(t(1), 2);
});

test("a star barrel next to a namespace re-export compiles", async () => {
  const dir = project({
    "leaf.ts": `export function deep(x: number): number { return x * 2; }
`,
    "shared/schema.ts": `export const schema: number = 1;
`,
    "index.ts": `export * as schema from "./shared/schema";
export * from "./leaf";
`,
    "a.ts": `import * as ns from "./index";
export function t(x: number): number { return ns.deep(x); }
` });
  const imports = {
    "a.ts": { "./index": join(dir, "index.ts") },
    "index.ts": { "./leaf": join(dir, "leaf.ts"), "./shared/schema": join(dir, "shared/schema.ts") },
  };
  const reasons = compile(dir, ["a.ts", "index.ts", "leaf.ts", "shared/schema.ts"], imports, join(dir, "out"), [],
    { "a.ts": ["t"] });
  assert.deepEqual(reasons, {});
  const { t } = await import(join(dir, "out/a.mjs"));
  assert.equal(t(3), 6);
});

test("a private barrel name does not hide a star export", async () => {
  const dir = project({
    "leaf.ts": `export function deep(x: number): number { return x * 2; }
`,
    "index.ts": `const deep = (x: number): number => -x;
export * from "./leaf";
`,
    "a.ts": `import * as ns from "./index";
export function t(x: number): number { return ns.deep(x); }
` });
  const imports = {
    "a.ts": { "./index": join(dir, "index.ts") },
    "index.ts": { "./leaf": join(dir, "leaf.ts") },
  };
  const reasons = compile(dir, ["a.ts", "index.ts", "leaf.ts"], imports, join(dir, "out"), [], { "a.ts": ["t"] });
  assert.deepEqual(reasons, {});
  const { t } = await import(join(dir, "out/a.mjs"));
  assert.equal(t(3), 6);
});

test("a default export is reachable through a star barrel", async () => {
  const dir = project({
    "leaf.ts": `export default function twice(x: number): number { return x * 2; }
export function deep(x: number): number { return x + 1; }
`,
    "index.ts": `export * from "./leaf";
export { default as twice } from "./leaf";
`,
    "a.ts": `import * as ns from "./index";
export function t(x: number): number { return ns.twice(x); }
` });
  const imports = {
    "a.ts": { "./index": join(dir, "index.ts") },
    "index.ts": { "./leaf": join(dir, "leaf.ts") },
  };
  const reasons = compile(dir, ["a.ts", "index.ts", "leaf.ts"], imports, join(dir, "out"), [], { "a.ts": ["t"] });
  assert.deepEqual(reasons, {});
  const { t } = await import(join(dir, "out/a.mjs"));
  assert.equal(t(3), 6);
});

test("a function declaration inside an initializer block is not a module need", async () => {
  const dir = project({
    "a.ts": `export function t(x: number): number { return x + base; }
{
  function helper(): number { return 41; }
  globalThis.__proofci_scratch = helper();
}
const base: number = 1;
` });
  const reasons = compile(dir, ["a.ts"], {}, join(dir, "out"), [], { "a.ts": ["t"] });
  assert.deepEqual(reasons, {});
  const { t } = await import(join(dir, "out/a.mjs"));
  assert.equal(t(1), 2);
});

test("a var read after its declaring block is not a module need", async () => {
  const dir = project({
    "a.ts": `export function t(x: number): number { return x + read(); }
function read(): number {
  if (Math.random() >= 0) { var y = 1; }
  return y;
}
` });
  const reasons = compile(dir, ["a.ts"], {}, join(dir, "out"), [], { "a.ts": ["t"] });
  assert.deepEqual(reasons, {});
  const { t } = await import(join(dir, "out/a.mjs"));
  assert.equal(t(1), 2);
});

test("inputs.json and inputs-ts.json hold the same cases in the same order", async () => {
  const dir = project({
    "a.ts": `export function t(x: number): number { return x + 1; }
` });
  const out = join(dir, "diff");
  const key = "a.ts::t";
  await differential({
    root: dir, out, module: "Ledger",
    signatures: { [key]: { file: "a.ts", name: "t", params: [{ kind: "number" }], result: { kind: "number" }, exported: true, async: false, lean: "t" } },
    files: ["a.ts"], imports: {}, cases: 12,
  });
  const leanInputs = JSON.parse(readFileSync(join(out, "inputs.json"), "utf8"));
  const tsInputs = JSON.parse(readFileSync(join(out, "inputs-ts.json"), "utf8"));
  assert.deepEqual(Object.keys(leanInputs), Object.keys(tsInputs));
  assert.equal(leanInputs[key].length, tsInputs[key].length);
  // The vacuity verdict at index i is for inputs.json[fn][i]: the TypeScript
  // example shown beside it must be the same case, not just the same position.
  leanInputs[key].forEach((args, i) => {
    const m = /\(Js\.lit \((-?\d+)\)\)/.exec(args[0]);
    assert.ok(m, args[0]);
    assert.equal(Number(m[1]), JSON.parse(tsInputs[key][i])[0], `case ${i} differs`);
  });
});

test("tuple inputs serialize as Lean products and stay aligned with the Node cases", async () => {
  const dir = project({
    "a.ts": `export function swap(p: readonly [number, string]): readonly [string, number] { const [a, b] = p; return [b, a]; }
export function flags(p: readonly [number, readonly [string, boolean]]): boolean { const [, [, flag]] = p; return flag; }
export function unbox(p: readonly [bigint]): bigint { const [x] = p; return x; }
export function empty(p: readonly []): number { return p.length; }
` });
  const translated = translate({ root: dir, module: "M", targets: ["a.ts::swap", "a.ts::flags", "a.ts::unbox", "a.ts::empty"] });
  assert.deepEqual(translated.failures, {});
  const out = join(dir, "diff");
  await differential({
    root: dir, out, module: "M", signatures: translated.signatures,
    files: ["a.ts"], imports: {}, cases: 6,
  });
  const leanInputs = JSON.parse(readFileSync(join(out, "inputs.json"), "utf8"));
  const tsInputs = JSON.parse(readFileSync(join(out, "inputs-ts.json"), "utf8"));
  assert.equal(leanInputs["a.ts::swap"].length, 6);
  assert.equal(tsInputs["a.ts::swap"].length, 6);
  leanInputs["a.ts::swap"].forEach(([term], i) => {
    const [[n, text]] = JSON.parse(tsInputs["a.ts::swap"][i]);
    const match = /^\(\(Js\.lit \((-?\d+)\)\), \((\[[^\]]*\]) : Js\.Str\)\)$/.exec(term);
    assert.ok(match, term);
    assert.equal(Number(match[1]), n);
    assert.deepEqual(JSON.parse(match[2].replace(/ /g, "")), [...text].map(c => c.codePointAt(0)));
  });
  assert.ok(leanInputs["a.ts::flags"].every(([term]) => /^\(/.test(term) && (term.includes("true") || term.includes("false"))));
  // Degenerate tuples erase in Lean but not in the JavaScript runtime input.
  assert.ok(tsInputs["a.ts::unbox"].every(text => /^\[\[-?\d+n\]\]$/.test(text)));
  assert.ok(leanInputs["a.ts::unbox"].every(([term]) => /^\(-?\d+ : Int\)$/.test(term)));
  assert.ok(tsInputs["a.ts::empty"].every(text => text === "[[]]"));
  assert.ok(leanInputs["a.ts::empty"].every(([term]) => term === "()"));
  const generated = readFileSync(join(out, "Differential.lean"), "utf8");
  assert.match(generated, /#eval ProofciDifferential\.agree "\d+" \(_root_\.a\.swap \(\(Js\.lit/);
  assert.match(generated, /some \(\(\[.*\] : Js\.Str\), \(Js\.lit/);
  assert.match(generated, /_root_\.a\.flags \(\(Js\.lit .*\), \(\(.*\), (true|false)\)\)/);
});

test("a namespace import of an empty barrel does not load its providers", async () => {
  const dir = project({
    "browser.ts": `const boom: number = (() => { throw new Error("browser only"); })();
export {};
`,
    "index.ts": `export * from "./browser";
`,
    "a.ts": `import * as ns from "./index";
export function t(x: number): number { return x + 1; }
` });
  const imports = {
    "a.ts": { "./index": join(dir, "index.ts") },
    "index.ts": { "./browser": join(dir, "browser.ts") },
  };
  const reasons = compile(dir, ["a.ts", "index.ts", "browser.ts"], imports, join(dir, "out"), [], { "a.ts": ["t"] });
  assert.deepEqual(reasons, {});
  const { t } = await import(join(dir, "out/a.mjs"));
  assert.equal(t(1), 2);
});

test("equivalence: a changed non-target export is reported by the broad layer", async () => {
  const base = project({
    "usage.ts": "export function overBudget(limit: number, used: number): boolean {\n"
      + "  return !!(limit && used > limit);\n}\n",
  });
  const head = project({
    "usage.ts": "export function overBudget(limit: number, used: number): boolean {\n"
      + "  return limit !== null && used > limit;\n}\n",
  });
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {}, files: ["usage.ts"], imports: {}, cases: 40 });
  const entry = result.equivalence["usage.ts::overBudget"];
  assert.equal(entry.state, "differ");
  assert.equal(entry.broad, true);
  assert.ok(entry.differences.some(d => d.includes("overBudget(0,")));
  assert.equal(result.broad.exports, 1);
  assert.equal(result.broad.compared, 1);
});

test("equivalence: a pull request touching no TypeScript module does no work", async () => {
  const unchanged = {
    "usage.ts": "export function f(x: number): number { return x; }\n",
    "types.js": "exports.value = require(\"./data.json\").value;\n",
    "data.json": `{ "value": 1 }\n`,
  };
  const base = project(unchanged);
  const head = project(unchanged);
  writeFileSync(join(head, "README.md"), "docs\n");
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {}, files: ["usage.ts", "types.js"], imports: {}, cases: 10 });
  assert.deepEqual(result.equivalence, {});
  assert.equal(result.broad.exports, 0);
});

test("equivalence: an export with no generatable parameters is listed as not compared", async () => {
  const base = project({ "usage.ts": "export interface A { n: unknown }\n"
    + "export function hasFunds(a: A): boolean { return Boolean(a.n); }\n" });
  const head = project({ "usage.ts": "export interface A { n: unknown }\n"
    + "export function hasFunds(a: A): boolean { return !a.n; }\n" });
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {}, files: ["usage.ts"], imports: {}, cases: 10 });
  const entry = result.equivalence["usage.ts::hasFunds"];
  assert.equal(entry.state, "skipped");
  assert.equal(entry.code, "behavior-generator");
});

test("equivalence: a brand-new export is not compared — there is no base version", async () => {
  const base = project({ "usage.ts": "export function f(x: number): number { return x; }\n" });
  const head = project({ "usage.ts": "export function f(x: number): number { return x; }\n"
    + "export function added(x: number): number { return x + 1; }\n" });
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {}, files: ["usage.ts"], imports: {}, cases: 10 });
  assert.deepEqual(result.equivalence, {});
  assert.equal(result.broad.exports, 1); // only f counted; `added` has nothing to compare with
});

test("equivalence: an importer of a changed module is compared too", async () => {
  const base = project({
    "core.ts": "export function helper(x: number): number { return x + 1; }\n",
    "usage.ts": 'import { helper } from "./core";\nexport function f(x: number): number { return helper(x); }\n',
  });
  const head = project({
    "core.ts": "export function helper(x: number): number { return x - 1; }\n",
    "usage.ts": 'import { helper } from "./core";\nexport function f(x: number): number { return helper(x); }\n',
  });
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {}, files: ["core.ts", "usage.ts"], imports: {}, cases: 40 });
  assert.equal(result.equivalence["usage.ts::f"].state, "differ");
  assert.equal(result.equivalence["core.ts::helper"].state, "differ");
});

test("equivalence: a repointed export alias compares the public name, not the helper", async () => {
  const base = project({
    "usage.ts": "function a(n: number): number { return n + 1; }\n"
      + "export { a as check };\n",
  });
  const head = project({
    "usage.ts": "function b(n: number): number { return n - 1; }\n"
      + "export { b as check };\n",
  });
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {}, files: ["usage.ts"], imports: {}, cases: 10 });
  assert.equal(result.equivalence["usage.ts::check"].state, "differ");
});

test("equivalence: a base re-export is followed to the declaring module", async () => {
  const base = project({
    "usage.ts": 'export { a as check } from "./impl";\n',
    "impl.ts": "export function a(n: number): number { return n > 0; }\n",
  });
  const head = project({
    "usage.ts": "export function check(n: number): number { return n >= 0; }\n",
    "impl.ts": "export function a(n: number): number { return n > 0; }\n",
  });
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {}, files: ["usage.ts", "impl.ts"], imports: {}, cases: 10 });
  assert.equal(result.equivalence["usage.ts::check"].state, "differ");
});

test("equivalence: a package the base never had reports its exports as new", async () => {
  const base = join(project({}), "missing");
  const head = project({
    "usage.ts": "export function f(x: number): number { return x; }\n",
  });
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {}, files: ["usage.ts"], imports: {}, cases: 10 });
  assert.deepEqual(result.equivalence, {});
  assert.equal(result.broad.exports, 0);
});

test("equivalence: a target past the budget is uncomparable — skipped is broad-only", async () => {
  const base = project({ "usage.ts": "export function t(x: number): number { return x; }\n" });
  const head = project({ "usage.ts": "export function t(x: number): number { return x + 1; }\n" });
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: { "usage.ts::t": { file: "usage.ts", name: "t",
      params: [{ kind: "number" }], async: false, exported: true } },
    files: ["usage.ts"], imports: {}, cases: 10, budget: 0 });
  const entry = result.equivalence["usage.ts::t"];
  assert.equal(entry.state, "uncomparable");
  assert.notEqual(entry.state, "skipped");
});

test("equivalence: targets never count toward the export cap", async () => {
  const base = project({
    "usage.ts": "export function t(x: number): number { return x; }\n"
      + "export function other(x: number): number { return x; }\n",
  });
  const head = project({
    "usage.ts": "export function t(x: number): number { return x + 1; }\n"
      + "export function other(x: number): number { return x + 1; }\n",
  });
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: { "usage.ts::t": { file: "usage.ts", name: "t",
      params: [{ kind: "number" }], async: false, exported: true } },
    files: ["usage.ts"], imports: {}, cases: 10, maxExports: 0 });
  assert.equal(result.equivalence["usage.ts::t"].state, "differ");
  assert.equal(result.equivalence["usage.ts::other"].state, "skipped");
  assert.equal(result.equivalence["usage.ts::other"].code, "behavior-cap");
});

test("equivalence: the coverage count includes clean comparisons", async () => {
  const base = project({
    "usage.ts": "export function same1(x: number): number { return x; }\n"
      + "export function same2(x: number): number { return x + 1; }\n"
      + "export function changed(x: number): number { return x; }\n",
  });
  const head = project({
    "usage.ts": "export function same1(x: number): number { return x; }\n"
      + "export function same2(x: number): number { return x + 1; }\n"
      + "export function changed(x: number): number { return x - 1; }\n",
  });
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {}, files: ["usage.ts"], imports: {}, cases: 10 });
  // "compared X of Y": all three exports ran — the two that matched still count.
  assert.equal(result.broad.exports, 3);
  assert.equal(result.broad.compared, 3);
  assert.equal(result.equivalence["usage.ts::changed"].state, "differ");
});

test("equivalence: a dependency bump can't prove sameness through stand-ins", async () => {
  const files = {
    "package-lock.json": null, // filled per side
    "usage.ts": 'import helper from "helpers";\n'
      + "export function f(x: number): number { return helper(x); }\n",
  };
  const base = project({ ...files, "package-lock.json": '{"version":1}' });
  const head = project({ ...files, "package-lock.json": '{"version":2}' });
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {}, files: ["usage.ts"], imports: {}, cases: 10 });
  // The importer is affected, but a stand-in on both sides can't prove the
  // upgraded dependency kept behaviour — it is listed as not compared.
  const entry = result.equivalence["usage.ts::f"];
  assert.equal(entry.state, "skipped");
  assert.ok(entry.reason.includes("dependencies"));
  const required = await equivalence({ root: head, base, out: join(head, "eq-required"),
    broad: false, signatures: { "usage.ts::f": { file: "usage.ts", name: "f",
      params: [{ kind: "number" }], exported: true } }, files: ["usage.ts"], imports: {}, cases: 10 });
  assert.equal(required.equivalence["usage.ts::f"].state, "uncomparable");
});

// The dispatcher's real semantics are part of the model: the emitted module
// imports the hash-verified helper transpiled from the vendored .ts, not a
// stand-in — including remeda's own wrong-arity error.
test("a verified remeda helper runs in Node, in both call forms and wrong arity", async () => {
  const internal = file => readFileSync(new URL(`../examples/ts-remeda/src/internal/${file}`, import.meta.url), "utf8");
  const constructs = JSON.parse(readFileSync(new URL("../docs/skills/proofci/constructs.json", import.meta.url), "utf8"));
  const purryTs = constructs.refused.find(entry => entry.files?.["purry.ts"]).files["purry.ts"];
  const dir = project({
    "internal/purryByArity.ts": internal("purryByArity.ts"),
    "internal/dataLastImplementation.ts": internal("dataLastImplementation.ts"),
    "purry.ts": purryTs,
    "a.ts": `import { purry2 } from "./internal/purryByArity";
export function f(data: number, n: number): number;
export function f(n: number): (data: number) => number;
export function f(dataOrN: number, n?: number): unknown {
  return purry2(fImpl, arguments.length, dataOrN, n);
}
const fImpl = (data: number, n: number) => data + n;
`,
    "g.ts": `import { purry } from "./purry";
export function g(data: number, n: number): number;
export function g(n: number): (data: number) => number;
export function g(dataOrN: number, n?: number): unknown {
  return purry(gImpl, arguments);
}
const gImpl = (data: number, n: number) => data + n;
` });
  const out = join(dir, "out");
  const imports = {
    "a.ts": { "./internal/purryByArity": join(dir, "internal/purryByArity.ts") },
    "g.ts": { "./purry": join(dir, "purry.ts") },
  };
  const reasons = compile(dir, ["a.ts", "g.ts"], imports, out, [], { "a.ts": ["f"], "g.ts": ["g"] });
  assert.deepEqual(reasons, {});
  const a = await import(pathToFileURL(join(out, "a.mjs")));
  const g = await import(pathToFileURL(join(out, "g.mjs")));
  assert.equal(a.f(3, 4), 7);   // data-first
  assert.equal(a.f(4)(3), 7);   // data-last, through the real dataLastImplementation1
  assert.equal(g.g(3, 4), 7);
  assert.equal(g.g(4)(3), 7);
  // An extra argument still reaches `dataFirst` — remeda tolerates the
  // excess; the model's purryN path never dispatches on it.
  assert.equal(g.g(1, 2, 3), 3);
});

// `purryWithLazyN` runs as remeda ships it: the transpiled helper reaches the
// real lazy data-last builder, so the curried form carries its `lazy` metadata
// and still computes what the data-first form does.
test("a verified remeda purryWithLazy helper runs in Node, in both call forms", async () => {
  const internal = file => readFileSync(new URL(`../examples/ts-remeda/src/internal/${file}`, import.meta.url), "utf8");
  const pinned = file => readFileSync(new URL(`./fixtures/remeda-2.62.4/internal/${file}`, import.meta.url), "utf8");
  const dir = project({
    "internal/purryWithLazyByArity.ts": pinned("purryWithLazyByArity.ts"),
    "internal/lazyDataLastImplementation.ts": pinned("lazyDataLastImplementation.ts"),
    "internal/dataLastImplementation.ts": internal("dataLastImplementation.ts"),
    "a.ts": `import { purryWithLazy2 } from "./internal/purryWithLazyByArity";
export function f(data: readonly number[], n: number): number[];
export function f(n: number): (data: readonly number[]) => number[];
export function f(dataOrN: readonly number[] | number, n?: number): unknown {
  return purryWithLazy2(fImpl, lazyImpl, arguments.length, dataOrN, n);
}
const fImpl = (data: readonly number[], n: number): number[] => data.slice(0, n);
function lazyImpl(n: number): (item: number) => number { return item => item + n; }
` });
  const out = join(dir, "out");
  const imports = { "a.ts": { "./internal/purryWithLazyByArity": join(dir, "internal/purryWithLazyByArity.ts") } };
  assert.deepEqual(compile(dir, ["a.ts"], imports, out, [], { "a.ts": ["f"] }), {});
  assert.ok(existsSync(join(out, "internal/lazyDataLastImplementation.mjs")), "the lazy builder is the real one");
  const a = await import(pathToFileURL(join(out, "a.mjs")));
  assert.deepEqual(a.f([1, 2, 3], 2), [1, 2]);
  const last = a.f(2);
  assert.deepEqual(last([1, 2, 3]), [1, 2]);
  assert.equal(typeof last.lazy, "function");
  assert.equal(last.lazyArgument, 2);
});

// The curried (data-last) form gets the same decimal materialization as the
// flat call: without it a generated decimal string reaches `.plus()` and Node
// throws where Lean returned a value — a false disagreement.
test("a curried decimal call materializes the real BigNumber on both forms", async () => {
  const internal = file => readFileSync(new URL(`../examples/ts-remeda/src/internal/${file}`, import.meta.url), "utf8");
  const dir = project({
    "internal/purryByArity.ts": internal("purryByArity.ts"),
    "internal/dataLastImplementation.ts": internal("dataLastImplementation.ts"),
    "a.ts": `import BigNumber from "bignumber.js";
import { purry2 } from "./internal/purryByArity";
export function f(data: BigNumber, n: number): BigNumber;
export function f(n: number): (data: BigNumber) => BigNumber;
export function f(dataOrN: BigNumber | number, n?: number): unknown {
  return purry2(fImpl, arguments.length, dataOrN, n);
}
const fImpl = (data: BigNumber, n: number): BigNumber => data.plus(n);
` });
  const modules = join(dirname(fileURLToPath(import.meta.url)), "node_modules");
  if (existsSync(modules)) symlinkSync(modules, join(dir, "node_modules"), "dir");
  const out = join(dir, "diff");
  const key = "a.ts::f";
  await differential({
    root: dir, out, module: "Ledger",
    signatures: { [key]: { file: "a.ts", name: "f",
      params: [{ kind: "decimal" }, { kind: "number" }],
      result: { kind: "decimal" }, exported: true, async: false, lean: "f",
      overloads: [{ lean: "f.last", curried: 1,
        params: [{ kind: "number" }, { kind: "decimal" }], result: { kind: "decimal" } }] } },
    files: ["a.ts"], imports: { "a.ts": { "./internal/purryByArity": join(dir, "internal/purryByArity.ts") } }, cases: 8,
  });
  const lean = readFileSync(join(out, "Differential.lean"), "utf8");
  const last = lean.split("\n").filter(line => line.includes("_root_.f.last "));
  assert.ok(last.length === 8, lean);
  // Every data-last case agreed to a concrete `some` — Node never threw on a
  // raw decimal string.
  assert.ok(last.every(line => line.includes("(some ") && line.endsWith(" false")), last.join("\n"));
});

test("equivalence: broadOnly reserves required keys without executing them as advisory exports", async () => {
  const base = project({
    "usage.ts": "export function target(x: number): number { return x; }\n"
      + "export function other(x: number): number { return x; }\n",
  });
  const head = project({
    "usage.ts": "export function target(x: number): number { return x + 10; }\n"
      + "export function other(x: number): number { return x + 1; }\n",
  });
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: { "usage.ts::target": { file: "usage.ts", name: "target",
      params: [{ kind: "number" }], async: false, exported: true } },
    files: ["usage.ts"], imports: {}, cases: 20, broadOnly: true });
  assert.equal(result.equivalence["usage.ts::target"], undefined);
  assert.equal(result.equivalence["usage.ts::other"].state, "differ");
  assert.equal(result.broad.exports, 1);
  assert.equal(result.broad.compared, 1);
});

test("equivalence: the real auction pricing defect still differs from the base", async () => {
  const constants = "export const AUCTION_TICK_DIVISOR = 100n;\n";
  const pricing = spacing => `import { AUCTION_TICK_DIVISOR } from '../constants';\n`
    + "export function deriveAuctionTickSpacing(floorPriceX96: bigint): bigint {\n"
    + "  const tickSpacing = floorPriceX96 / AUCTION_TICK_DIVISOR;\n"
    + "  return tickSpacing > 0n ? tickSpacing : 1n;\n"
    + "}\n"
    + "export function deriveAuctionPricing(rawFloorPriceX96: bigint): { floorPriceX96: bigint; tickSpacing: bigint } {\n"
    + "  const tickSpacing = deriveAuctionTickSpacing(rawFloorPriceX96);\n"
    + `  return { floorPriceX96: ${spacing}, tickSpacing };\n`
    + "}\n";
  const correct = "rawFloorPriceX96 - (rawFloorPriceX96 % tickSpacing)";
  const base = project({
    "src/constants.ts": constants,
    "src/config/price.ts": pricing(correct),
  });
  const head = project({
    "src/constants.ts": constants,
    "src/config/price.ts": pricing(`${correct} + tickSpacing`),
  });
  const result = await equivalence({ root: head, base, out: join(head, "eq"), broad: false,
    signatures: { "src/config/price.ts::deriveAuctionPricing": {
      file: "src/config/price.ts", name: "deriveAuctionPricing",
      params: [{ kind: "bigint" }], async: false, exported: true } },
    files: ["src/config/price.ts", "src/constants.ts"], imports: {}, cases: 40 });
  const entry = result.equivalence["src/config/price.ts::deriveAuctionPricing"];
  assert.equal(entry.state, "differ");
  assert.ok(entry.count > 0);
  assert.ok(entry.evidence.length > 0);
});


test("equivalence: caller extraction preserves bigint inputs", async () => {
  const base = project({
    "usage.ts": "function helper(x: bigint): bigint { return x + 1n; }\n"
      + "export function f(x: bigint): bigint { return helper(x); }\n",
  });
  const head = project({
    "usage.ts": 'import { helper } from "./core";\n'
      + "export function f(x: bigint): bigint { return helper(x); }\n",
    "core.ts": "export function helper(x: bigint): bigint { return x + 2n; }\n",
  });
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: { "core.ts::helper": { file: "core.ts", name: "helper",
      params: [{ kind: "bigint" }], async: false, exported: true } },
    files: ["core.ts", "usage.ts"], imports: {}, cases: 20 });
  const caller = result.equivalence["usage.ts::f"];
  assert.equal(caller.state, "differ");
  assert.equal(caller.evidence[0].input[0].__proofciValue, "bigint");
});

test("equivalence: the broad export path preserves bigint inputs", async () => {
  const base = project({ "usage.ts": "export function shift(x: bigint): bigint { return x + 1n; }\n" });
  const head = project({ "usage.ts": "export function shift(x: bigint): bigint { return x + 2n; }\n" });
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {}, files: ["usage.ts"], imports: {}, cases: 20 });
  const entry = result.equivalence["usage.ts::shift"];
  assert.equal(entry.state, "differ");
  assert.equal(entry.evidence[0].input[0].__proofciValue, "bigint");
  assert.equal(result.broad.compared, 1);
});

test("equivalence: a finite bigint-or-number union keeps both runtime arms", async () => {
  const body = result => `export function priceKind(x: bigint | number): number {\n`
    + `  return typeof x === "bigint" ? ${result} : 0;\n`
    + "}\n";
  const base = project({ "usage.ts": body("1") });
  const head = project({ "usage.ts": body("2") });
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {}, files: ["usage.ts"], imports: {}, cases: 20 });
  const entry = result.equivalence["usage.ts::priceKind"];
  assert.equal(entry.state, "differ");
  assert.equal(entry.evidence[0].input[0].__proofciValue, "bigint");
});

test("equivalence: a resolved indexed-access lock-mode union generates its modes", async () => {
  const files = result => ({
    "types.ts": 'export type LockRecipientInput = { mode: "timelock" } | { mode: "buybackBurn" };\n',
    "usage.ts": 'import type { LockRecipientInput } from "./types";\n'
      + 'export type QuickLaunchLockMode = LockRecipientInput["mode"] | "burn" | "creatorFees";\n'
      + "export function structural(mode: QuickLaunchLockMode): boolean {\n"
      + `  return mode === "burn" ? ${result} : false;\n`
      + "}\n",
  });
  const base = project(files("true"));
  const head = project(files("false"));
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {}, files: ["usage.ts", "types.ts"], imports: {}, cases: 20 });
  assert.equal(result.equivalence["usage.ts::structural"].state, "differ");
});

test("equivalence: bounded records and union-of-intersection aliases generate valid inputs", async () => {
  const body = result => 'export type PermanentTimelockParams = {\n'
    + '  lockMode?: "burn" | "timelock"\n'
    + "} & (\n"
    + '  | { chainId: number; endBlock: bigint; unlockBlock: bigint }\n'
    + '  | { endTimeSeconds: bigint | number; unlockTimeSeconds: bigint | number }\n'
    + ");\n"
    + "export function permanent(params: PermanentTimelockParams): boolean {\n"
    + `  if (params.lockMode === "burn") return ${result};\n`
    + '  if ("endTimeSeconds" in params) return Number(params.unlockTimeSeconds) > Number(params.endTimeSeconds);\n'
    + "  return params.unlockBlock > params.endBlock;\n"
    + "}\n";
  const base = project({ "usage.ts": body("true") });
  const head = project({ "usage.ts": body("false") });
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {}, files: ["usage.ts"], imports: {}, cases: 20 });
  assert.equal(result.equivalence["usage.ts::permanent"].state, "differ");
});

test("equivalence: nested optional record fields stay in the declared domain", async () => {
  const body = result => 'export interface MatchParams {\n'
    + "  chainId: number\n"
    + "  startBlock: bigint\n"
    + '  lock?: { mode: "burn" | "timelock"; permanent: boolean } | null\n'
    + "}\n"
    + "export function locked(params: MatchParams): boolean {\n"
    + `  return params.lock?.mode === "burn" ? ${result} : false;\n`
    + "}\n";
  const base = project({ "usage.ts": body("true") });
  const head = project({ "usage.ts": body("false") });
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {}, files: ["usage.ts"], imports: {}, cases: 20 });
  assert.equal(result.equivalence["usage.ts::locked"].state, "differ");
});

test("equivalence: recursive record generation is bounded", async () => {
  const body = result => "export interface Node { value: bigint; next?: Node }\n"
    + "export function deep(node: Node): boolean {\n"
    + `  return node.next ? ${result} : false;\n`
    + "}\n";
  const base = project({ "usage.ts": body("true") });
  const head = project({ "usage.ts": body("false") });
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {}, files: ["usage.ts"], imports: {}, cases: 20 });
  assert.equal(result.equivalence["usage.ts::deep"].state, "differ");
});

test("equivalence: an unresolved record field type is not widened", async () => {
  const text = 'import type { Address } from "missing-package";\n'
    + "export interface Params { currency: Address; amount: bigint }\n"
    + "export function usesAddress(params: Params): bigint { return params.amount; }\n";
  const base = project({ "usage.ts": text });
  const head = project({ "usage.ts": text.replace("return params.amount", "return params.amount + 1n") });
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {}, files: ["usage.ts"], imports: {}, cases: 5 });
  const entry = result.equivalence["usage.ts::usesAddress"];
  assert.equal(entry.state, "skipped");
  assert.equal(entry.code, "behavior-generator");
  assert.match(entry.reason, /currency/);
  assert.match(entry.reason, /any|unresolved/);
});

test("generator covers both null and undefined for a both-optional input", () => {
  const type = { kind: "optional", inner: { kind: "number" }, nothing: "null", both: true };
  const values = hits([...Array(80).keys()], type);
  assert.ok(values.some(v => v === null), "null was never generated");
  assert.ok(values.some(v => v === undefined), "undefined was never generated");
  assert.ok(values.some(v => typeof v === "number"), "the present arm was never generated");
});

test("generator bounds recursive per-value work", () => {
  const node = { kind: "record", lean: "Node", fields: [
    { name: "children", type: { kind: "array", item: { kind: "recursive", lean: "Node" } } },
  ] };
  const count = value => {
    if (!value || typeof value !== "object") return 1;
    if (Array.isArray(value)) return 1 + value.reduce((n, item) => n + count(item), 0);
    return 1 + Object.values(value).reduce((n, item) => n + count(item), 0);
  };
  for (const seed of [...Array(40).keys()]) {
    const made = generator(seed)(node);
    assert.ok(count(made) <= 160, `seed ${seed} generated ${count(made)} nodes`);
  }
});

test("equivalence: recursive records without a finite inhabitant are explicit skips", async () => {
  const types = "export interface Selfish { value: number; next: Selfish }\n"
    + "export interface Left { right: Right }\n"
    + "export interface Right { left: Left }\n";
  const base = project({ "usage.ts": types
    + "export function selfRef(x: Selfish): number { return x.value; }\n"
    + "export function mutual(x: Left): number { return 0; }\n" });
  const head = project({ "usage.ts": types
    + "export function selfRef(x: Selfish): number { return x.value + 1; }\n"
    + "export function mutual(x: Left): number { return 1; }\n" });
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {}, files: ["usage.ts"], imports: {}, cases: 5 });
  for (const name of ["selfRef", "mutual"]) {
    const entry = result.equivalence[`usage.ts::${name}`];
    assert.equal(entry.state, "skipped", name);
    assert.equal(entry.code, "behavior-generator", name);
    assert.match(entry.reason, /finite inhabitant/, name);
  }
});

test("equivalence: null and undefined arms are both compared", async () => {
  const base = project({ "usage.ts": "export function classify(x: number | null | undefined): number { return 0; }\n" });
  const head = project({ "usage.ts": "export function classify(x: number | null | undefined): number {\n"
    + "  return x === null ? 1 : x === undefined ? 2 : 0;\n}\n" });
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {}, files: ["usage.ts"], imports: {}, cases: 5 });
  const entry = result.equivalence["usage.ts::classify"];
  assert.equal(entry.state, "differ");
  assert.ok(entry.differences.some(d => d.includes("classify(null)")), entry.differences.join("\n"));
  assert.ok(entry.differences.some(d => d.includes("classify(undefined)")), entry.differences.join("\n"));
});

test("equivalence: exactOptionalPropertyTypes keeps present undefined outside the input domain", async () => {
  const config = JSON.stringify({ compilerOptions: { strict: true, exactOptionalPropertyTypes: true } });
  const base = project({ "tsconfig.json": config,
    "usage.ts": "export function presentUndefined(x: { value?: number }): number { return 0; }\n" });
  const head = project({ "tsconfig.json": config,
    "usage.ts": "export function presentUndefined(x: { value?: number }): number {\n"
      + "  return \"value\" in x && x.value === undefined ? 1 : 0;\n}\n" });
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {}, files: ["usage.ts"], imports: {}, cases: 12 });
  assert.equal(result.equivalence["usage.ts::presentUndefined"], undefined);
  assert.equal(result.broad.compared, 1);
});

test("equivalence: exactOptionalPropertyTypes still generates optional omission", async () => {
  const config = JSON.stringify({ compilerOptions: { strict: true, exactOptionalPropertyTypes: true } });
  const base = project({ "tsconfig.json": config,
    "usage.ts": "export function missing(x: { value?: number }): number { return \"value\" in x ? 1 : 0; }\n" });
  const head = project({ "tsconfig.json": config,
    "usage.ts": "export function missing(x: { value?: number }): number { return \"value\" in x ? 1 : 2; }\n" });
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {}, files: ["usage.ts"], imports: {}, cases: 5 });
  const entry = result.equivalence["usage.ts::missing"];
  assert.equal(entry.state, "differ");
  assert.ok(entry.differences.some(d => d.includes("missing({})")), entry.differences.join("\n"));
});

test("equivalence: overloaded public call signatures are explicit skips", async () => {
  const body = result => "export function select(x: number): number;\n"
    + "export function select(x: \"ok\"): number;\n"
    + "export function select(x: number | string): number {\n"
    + `  return typeof x === "string" && x !== "ok" ? ${result} : 0;\n`
    + "}\n";
  const base = project({ "usage.ts": body("0") });
  const head = project({ "usage.ts": body("1") });
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {}, files: ["usage.ts"], imports: {}, cases: 12 });
  const entry = result.equivalence["usage.ts::select"];
  assert.equal(entry.state, "skipped");
  assert.equal(entry.code, "behavior-generator");
  assert.match(entry.reason, /overload/);
  assert.equal(result.broad.compared, 0);
});

test("equivalence: an annotated variable export uses its public callable domain", async () => {
  const body = result => "export const choose: (x: \"ok\") => number = (x: string): number => {\n"
    + `  return x !== "ok" ? ${result} : 0;\n`
    + "};\n";
  const base = project({ "usage.ts": body("0") });
  const head = project({ "usage.ts": body("1") });
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {}, files: ["usage.ts"], imports: {}, cases: 12 });
  assert.equal(result.equivalence["usage.ts::choose"], undefined);
  assert.equal(result.broad.compared, 1);
});

test("equivalence: an overloaded variable export is an explicit skip", async () => {
  const body = result => "export const choose: { (x: number): number; (x: \"ok\"): number } = (x: number | string): number => {\n"
    + `  return typeof x === "string" && x !== "ok" ? ${result} : 0;\n`
    + "};\n";
  const base = project({ "usage.ts": body("0") });
  const head = project({ "usage.ts": body("1") });
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {}, files: ["usage.ts"], imports: {}, cases: 12 });
  const entry = result.equivalence["usage.ts::choose"];
  assert.equal(entry.state, "skipped");
  assert.equal(entry.code, "behavior-generator");
  assert.match(entry.reason, /overload/);
});

test("equivalence: a void this receiver is not an input and ordinary parameters still compare", async () => {
  const body = result => "export function receiver(this: void, x: number): number {\n"
    + `  return x > 2 ? ${result} : 0;\n`
    + "}\n";
  const base = project({ "usage.ts": body("1") });
  const head = project({ "usage.ts": body("2") });
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {}, files: ["usage.ts"], imports: {}, cases: 12 });
  const entry = result.equivalence["usage.ts::receiver"];
  assert.equal(entry.state, "differ");
  assert.equal(entry.evidence[0].input.length, 1);
});

test("equivalence: a nonvoid this receiver is not generated as an ordinary argument", async () => {
  const text = "export function receiver(this: { tag: string }, x: number): number {\n"
    + "  return this.tag === \"\" ? x : 0;\n"
    + "}\n";
  const base = project({ "usage.ts": text });
  const head = project({ "usage.ts": text.replace("this.tag === \"\" ? x : 0", "this.tag === \"\" ? 1 : 0") });
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {}, files: ["usage.ts"], imports: {}, cases: 12 });
  const entry = result.equivalence["usage.ts::receiver"];
  assert.equal(entry.state, "skipped");
  assert.equal(entry.code, "behavior-generator");
  assert.match(entry.reason, /this.*receiver/);
});

test("equivalence: intersections with class constituents are explicit skips", async () => {
  const body = result => "export class Box { private brand = 1 }\n"
    + "export function classify(x: Box & { tag: string }): number {\n"
    + `  return x instanceof Box ? 0 : ${result};\n`
    + "}\n";
  const base = project({ "usage.ts": body("0") });
  const head = project({ "usage.ts": body("1") });
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {}, files: ["usage.ts"], imports: {}, cases: 12 });
  const entry = result.equivalence["usage.ts::classify"];
  assert.equal(entry.state, "skipped");
  assert.equal(entry.code, "behavior-generator");
  assert.match(entry.reason, /intersection constituent/);
  assert.match(entry.reason, /Box/);
});

test("equivalence: nested intersections enforce constituent restrictions", async () => {
  const body = result => "export class Box { private brand = 1 }\n"
    + "export type Nested = { inner: { a: number } & Box }\n"
    + "export function nested(x: Nested): number {\n"
    + `  return x.inner instanceof Box ? 0 : ${result};\n`
    + "}\n";
  const base = project({ "usage.ts": body("0") });
  const head = project({ "usage.ts": body("1") });
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {}, files: ["usage.ts"], imports: {}, cases: 12 });
  const entry = result.equivalence["usage.ts::nested"];
  assert.equal(entry.state, "skipped");
  assert.equal(entry.code, "behavior-generator");
  assert.match(entry.reason, /inner/);
  assert.match(entry.reason, /intersection constituent/);
});

test("equivalence: intersections reject non-plain-object constituents", async () => {
  const body = result => "export function hybrid(x: { a: number } & number[]): number {\n"
    + `  return Array.isArray(x) ? 0 : ${result};\n`
    + "}\n";
  const base = project({ "usage.ts": body("0") });
  const head = project({ "usage.ts": body("1") });
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {}, files: ["usage.ts"], imports: {}, cases: 12 });
  const entry = result.equivalence["usage.ts::hybrid"];
  assert.equal(entry.state, "skipped");
  assert.equal(entry.code, "behavior-generator");
  assert.match(entry.reason, /intersection constituent/);
});

test("equivalence: broad scalar generation keeps regressions beyond small edges in scope", async () => {
  const base = project({ "usage.ts": "export function threshold(x: number): number { return x > 2 ? 1 : 0; }\n" });
  const head = project({ "usage.ts": "export function threshold(x: number): number { return x > 2 ? 2 : 0; }\n" });
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {}, files: ["usage.ts"], imports: {}, cases: 40 });
  const entry = result.equivalence["usage.ts::threshold"];
  assert.equal(entry.state, "differ");
  assert.ok(entry.evidence[0].input[0] > 2, JSON.stringify(entry.evidence[0].input));
});

test("equivalence: dangling and escaping symlinks are skipped conservatively", async () => {
  const text = "export function same(x: number): number { return x; }\n";
  const base = project({ "usage.ts": text });
  const head = project({ "usage.ts": text });
  const outside = join(root, "outside-typescript.ts");
  writeFileSync(outside, "export function escaped(x: number): number { return x + 1; }\n");
  symlinkSync(outside, join(head, "escaping.ts"));
  symlinkSync(join(head, "missing-target.ts"), join(head, "dangling.ts"));
  symlinkSync(root, join(head, "linked-dir"), "dir");
  const result = await equivalence({ root: head, base, out: join(head, "eq"),
    signatures: {}, files: ["usage.ts"], imports: {}, cases: 5 });
  assert.deepEqual(result.equivalence, {});
  assert.equal(result.broad.exports, 0);
});

test("an `unknown` input meets every `typeof` result and built-in class, and replays by name", async () => {
  const { UNKNOWN_POOL, cloneInput, decodeValue, encodeValue, unknownTerm } = await import("./shrink-core.mjs");
  const { term } = await import("./differential.mjs");
  const made = UNKNOWN_POOL.map((_, index) => generator(1000 + index)({ kind: "unknown" }));
  assert.deepEqual(new Set(made.map(v => v === null ? "null" : typeof v)),
    new Set(["undefined", "null", "boolean", "number", "string", "bigint", "symbol", "function", "object"]));
  const terms = made.map(v => term({ kind: "unknown" }, v));
  assert.ok(terms.includes("Js.Unknown.null") && terms.includes("Js.Unknown.sym"));
  assert.ok(terms.includes('(Js.Unknown.obj ["Object", "Uint16Array"])'), terms.join("\n"));
  assert.ok(terms.includes("(Js.Unknown.obj [])"), "a null-prototype object is an instance of nothing");
  assert.ok(terms.includes('(Js.Unknown.obj ["Object", "Function"])'), "an object can inherit from Function.prototype and still be typeof object");
  assert.ok(terms.includes('(Js.Unknown.fn ["Object", "Function"])'));
  for (const value of made) {
    // A value JSON can't carry round-trips by pool name, and each call gets a fresh one.
    const back = decodeValue(JSON.parse(JSON.stringify(encodeValue(value))));
    assert.equal(unknownTerm(back), unknownTerm(value));
    const copy = cloneInput(value);
    assert.equal(unknownTerm(copy), unknownTerm(value));
    if (value !== null && (typeof value === "object" || typeof value === "function")) assert.notEqual(copy, value);
  }
  // Outside the model: a replayed name the pool doesn't have is refused, and a
  // value whose prototype chain can't be read (a revoked proxy) has no term,
  // so neither can be counted as an agreement.
  assert.throws(() => decodeValue({ __proofciValue: "unknown", value: "proxy" }), /malformed encoded replay value|no `unknown` value named proxy/);
  const { proxy, revoke } = Proxy.revocable({}, {});
  revoke();
  assert.throws(() => unknownTerm(proxy), TypeError);
});

import { isEffectOption, plainOptions, schemaHooks } from "./differential.mjs";
import { Option as EffectOption } from "effect";

test("schema hooks route only calls on the imported Schema namespace through the run's stub", () => {
  const js = `import { Schema } from "effect";\nimport * as S from "effect/Schema";\nconst a = Schema.decodeUnknownEffect(Body)(x);\nconst b = S.encodeEffect(Body)(y);\nconst c = Other.decodeUnknownEffect(Body);\n`;
  const out = schemaHooks(js);
  assert.match(out, /\(globalThis\.__proofciSchemaCall \?\? \(\(_m, f, \.\.\.a\) => f\(\.\.\.a\)\)\)\("decodeUnknownEffect", Schema\.decodeUnknownEffect, Body\)\(x\)/);
  assert.match(out, /\("encodeEffect", S\.encodeEffect, Body\)\(y\)/);
  assert.match(out, /Other\.decodeUnknownEffect\(Body\)/);
  assert.equal(schemaHooks("const x = Schema.decodeUnknownEffect(B);\n"), "const x = Schema.decodeUnknownEffect(B);\n", "no effect import, no hook");
});

test("effect Option values are told apart from plain objects and read back by their type", () => {
  assert.ok(isEffectOption(EffectOption.some(1)));
  assert.ok(isEffectOption(EffectOption.none()));
  assert.ok(!isEffectOption({ _tag: "Some", value: 1 }), "a plain record with a `_tag` is not an Option");
  const type = { kind: "optional", nothing: "undefined", effectOption: true, inner: { kind: "number" } };
  assert.equal(plainOptions(type, EffectOption.some(2)), 2);
  assert.equal(plainOptions(type, EffectOption.none()), undefined);
  assert.deepEqual(plainOptions({ kind: "array", item: type }, [EffectOption.some(1), EffectOption.none()]), [1, undefined]);
});

test("a declared schema decoder is answered by the world on fulfilled, failure and defect paths", async () => {
  const dir = project({
    "package.json": `{"type":"module","dependencies":{"effect":"4.1.5"}}\n`,
    "a.ts": `import { Effect, Option, Schema } from "effect";
class LoadError extends Schema.TaggedError<LoadError>()("LoadError", { message: Schema.String }) {}
const Body = Schema.Struct({ id: Schema.String, n: Schema.Number });
export function parse(s: string): Effect.Effect<number, LoadError> {
  return Schema.decodeUnknownEffect(Body)(s).pipe(Effect.map(b => b.n + 1), Effect.mapError(e => new LoadError({ message: e._tag })));
}
export function need(x: number | undefined): Effect.Effect<number> {
  return Effect.fromNullishOr(x).pipe(Effect.map(v => v > 0 ? 1 : 0), Effect.catchTag("NoSuchElementError", e => Effect.succeed(-1)));
}
export function pick(o: Option.Option<number>): Effect.Effect<Option.Option<number>, LoadError> {
  return Effect.fromOption(o).pipe(Effect.map(v => v > 0 ? Option.some(v) : Option.none<number>()), Effect.mapError(e => new LoadError({ message: e._tag })));
}
` });
  symlinkSync(join(dirname(fileURLToPath(import.meta.url)), "node_modules"), join(dir, "node_modules"), "dir");
  const effects = [{ id: "decodeBody", decode: "a.ts::Body", kind: "read" }];
  const translated = translate({ root: dir, module: "M", targets: ["a.ts::parse", "a.ts::need", "a.ts::pick"], requireTypes: true, effects });
  assert.deepEqual(translated.failures, {});
  const out = join(dir, "diff");
  const result = await differential({ root: dir, out, module: "M", signatures: translated.signatures, files: translated.files,
    imports: translated.imports, cases: 24, effects: translated.effectList, effectsUsed: translated.effects, services: translated.serviceList ?? [] });
  assert.deepEqual(result.skipped, []);
  const lean = readFileSync(join(out, "Differential.lean"), "utf8");
  const parse = lean.split("\n").filter(line => line.includes("_root_.a.parse"));
  assert.ok(parse.some(line => /Op\.decodeBody => Js\.Answer\.value \(Js\.Settled\.fulfilled/.test(line)), "a decoded body");
  assert.ok(parse.some(line => /Op\.decodeBody => Js\.Answer\.value \(Js\.Settled\.failed \(Proofci\.Effects\.Failure\.SchemaError/.test(line)), "a SchemaError");
  assert.ok(parse.some(line => /agreeDefectAsync .*Op\.decodeBody => Js\.Answer\.reject/.test(line)), "a defect");
  // The Node run saw the world's answer, not the real schema: a fulfilled case's expectation is its `n + 1`.
  const fulfilled = parse.find(line => /Js\.Settled\.fulfilled \(_root_\.Proofci\.Inline\.\w+\.mk \(\[[^\]]*\] : Js\.Str\) \(Js\.lit \((-?\d+)\)\)\)\)/.test(line));
  const n = Number(/Js\.Settled\.fulfilled \(_root_\.Proofci\.Inline\.\w+\.mk \(\[[^\]]*\] : Js\.Str\) \(Js\.lit \((-?\d+)\)\)\)\)/.exec(fulfilled)[1]);
  assert.ok(fulfilled.includes(`Js.lit (${n + 1})`), fulfilled);
  const need = lean.split("\n").filter(line => line.includes("_root_.a.need"));
  assert.ok(need.some(line => /_root_\.a\.need none .*Js\.lit \(-1\)/.test(line)), "undefined is caught as NoSuchElementError");
  const pick = lean.split("\n").filter(line => line.includes("_root_.a.pick"));
  assert.ok(pick.some(line => /_root_\.a\.pick none .*Proofci\.Effects\.Failure\.LoadError/.test(line)), "Option.none fails");
  assert.ok(pick.some(line => /_root_\.a\.pick \(some .*\(some \(Js\.Settled\.fulfilled \(some /.test(line)), "an Option result reads back");
});
