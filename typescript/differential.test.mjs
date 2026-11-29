import { after, test } from "node:test";
import assert from "node:assert/strict";

import { generator } from "./differential.mjs";

const hits = (seeds, make) => seeds.map(s => generator(s)(make));

test("generator biases optional toward the nothing value", () => {
  const type = { kind: "optional", inner: { kind: "number" }, nothing: "undefined" };
  const none = hits([...Array(20).keys()], type).filter(v => v === undefined).length;
  assert.ok(none >= 6, `only ${none}/20 generated values were undefined`);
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

import { mkdtempSync, mkdirSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { pathToFileURL } from "node:url";
import { compile, differential } from "./differential.mjs";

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
