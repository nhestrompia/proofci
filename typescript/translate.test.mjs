import assert from "node:assert/strict";
import { mkdirSync, mkdtempSync, readFileSync, rmSync, symlinkSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { after, test } from "node:test";
import { Effect, Schema } from "effect";
import { differential } from "./differential.mjs";
import { Scope, translate } from "./translate.mjs";

const dir = mkdtempSync(join(tmpdir(), "translate-"));
after(() => rmSync(dir, { recursive: true, force: true }));
let count = 0;

function run(source, extra = {}, target = "f") {
  const root = join(dir, `p${count++}`);
  mkdirSync(root);
  writeFileSync(join(root, "a.ts"), source);
  for (const [path, text] of Object.entries(extra)) {
    mkdirSync(dirname(join(root, path)), { recursive: true });
    writeFileSync(join(root, path), text);
  }
  return translate({ root, module: "M", targets: [`a.ts::${target}`] });
}

function runBatch(files, targets, options = {}) {
  const root = join(dir, `p${count++}`);
  mkdirSync(root);
  for (const [path, text] of files) {
    mkdirSync(dirname(join(root, path)), { recursive: true });
    writeFileSync(join(root, path), text);
  }
  return translate({ root, module: "M", targets, requireTypes: true, ...options });
}

const failure = (source, extra, target) => {
  const result = run(source, extra, target);
  return result.failures[`a.ts::${target ?? "f"}`] ?? result.fatal;
};

function rejects(source, pattern, extra) {
  const reason = failure(source, extra);
  assert.ok(reason, `accepted:\n${source}`);
  assert.match(reason, pattern);
}

function emits(source, ...fragments) {
  const result = run(source);
  assert.deepEqual(result.failures, {}, source);
  for (const fragment of fragments) assert.ok(result.source.includes(fragment), `${fragment}\nin\n${result.source}`);
}

test("arithmetic binds each step, so a failure stops the function", () => {
  emits("export function f(a: number) { return a + 1 - 2; }", "Js.add a", "Js.sub tmp1");
});

test("floored division keeps the exact quotient", () => {
  emits("export function f(a: number, b: number) { return Math.floor(a / b); }", "Js.floorDiv a b");
  emits("export function f(a: number, b: number) { return Math.ceil(a / b); }", "Js.ceilDiv a b");
  emits("export function f(a: number, b: number) { return a / b; }", "Js.Dbl.div a b");
  emits("export function f(a: number) { return a * 0.5; }", "Js.Dbl.mul a (Js.Dbl.lit 0x3fe0000000000000)");
  emits("export function f() { return 9007199254740993; }", "Js.Dbl.lit 0x");
  emits("export function f(a: number) { return Math.round(a * 10) / 10; }", "Core.F64.jsround", "Js.Dbl.div");
  emits("export function f(a: number) { return Math.sign(a); }", "Core.F64.sign");
});

test("a computed integer that can't be `-0` lifts plainly into doubles", () => {
  // clampInt(0) is a literal or a `number` parameter on every return path, so
  // `freeUnits` is provably not `-0` and `Js.Dbl.ofNumR` keeps it provable.
  emits(`export function clampInt(n: number) { return n < 0 ? 0 : n; }
const freeUnits = clampInt(0);
export function f(price: number) { return price + freeUnits + 0.5; }`, "Js.Dbl.ofNumR");
});

test("a computed integer that may be `-0` still lifts through ofNumNe", () => {
  // `*` can produce `-0`, so the lift must keep its runtime `0` refusal.
  emits(`export function double(n: number) { return n * 0; }
const zeroish = double(1);
export function f(price: number) { return price + zeroish + 0.5; }`, "Js.Dbl.ofNumNe");
});

test("a parameter returned by a helper is only as `-0`-safe as its argument", () => {
  // `n` is `-0`-free only because the call passes a literal; passing `n * 0`
  // (which is `-0` in JavaScript) must keep the runtime `0` refusal.
  emits(`export function clampInt(n: number) { return n < 0 ? 0 : n; }
const freeUnits = clampInt(0 * -1);
export function f(price: number) { return price + freeUnits + 0.5; }`, "Js.Dbl.ofNumNe");
});

test("literal products that come out `+0` lift plainly", () => {
  // `0 * 1` is `+0`, so the const can lift without the runtime `0` refusal.
  emits(`export function clampInt(n: number) { return n < 0 ? 0 : n; }
const freeUnits = clampInt(0 * 1);
export function f(price: number) { return price + freeUnits + 0.5; }`, "Js.Dbl.ofNumR");
});

test("the right side of && only runs when it has to", () => {
  emits(`function g(a: number): boolean { return a > 0; }
    export function f(a: number) { return a !== 0 && g(a); }`, "if ¬(a.val = 0) then");
});

test("names Lean reserves are escaped", () => {
  emits("interface A { to: number } export function f(a: A) { return a.to; }", "a.«to»");
});

test("fixed tuples translate to Lean products with static projections", () => {
  emits("export function f(p: readonly [number, string]): number { return p[0] + p.length; }",
    "(p : (Js.Num × Js.Str))", "Js.add p.1 (Js.lit (2))");
  emits("export function f(p: [number, string, boolean]): boolean { return p[2]; }",
    "(p : (Js.Num × Js.Str × Bool))", "Result.ok p.2.2");
  emits("export function f(p: readonly [number, string]): readonly [string, number] { const [a, b] = p; return [b, a]; }",
    "let a ← Result.ok (p.1)", "let b ← Result.ok (p.2)", "Result.ok (b, a)");
  emits("export function f(p: readonly [number, readonly [string, boolean]]): boolean { const [, [, flag]] = p; return flag; }",
    "(p : (Js.Num × (Js.Str × Bool)))", "let flag ← Result.ok (p.2.2)");
  emits("interface R { pair: readonly [number, string] } export function f(r: R): string { return r.pair[1]; }",
    "Result.ok r.pair.2");
  emits("export function f(): readonly [number, string] { const p = [1, \"x\"] as const; return p; }",
    "Result.ok p", "((Js.lit (1)), (js!\"x\"))");
});

test("empty and one-element fixed tuples erase their degenerate product wrappers", () => {
  emits("export function f(p: readonly []): number { return p.length; }", "(p : Unit)", "Js.lit (0)");
  const one = run("export function f(p: readonly [number]): number { const [x] = p; return x + p.length; }");
  assert.deepEqual(one.failures, {});
  assert.ok(one.source.includes("(p : Js.Num)"), one.source);
  assert.ok(one.source.includes("let x ← Result.ok (p)"), one.source);
  // Runtime input generation still needs the source-level one-element array;
  // only the Lean representation erases the wrapper.
  assert.deepEqual(one.signatures["a.ts::f"].params, [{ kind: "tuple", elements: [{ kind: "number" }] }]);
});

test("bigint tuples translate in parameters and results", () => {
  const result = run("export function f(a: bigint, b: bigint): readonly [bigint, bigint] { return [a / b, a % b]; }");
  assert.deepEqual(result.failures, {});
  assert.ok(result.source.includes("Result (Int × Int)"), result.source);
  assert.deepEqual(result.signatures["a.ts::f"].result, {
    kind: "tuple", elements: [{ kind: "bigint" }, { kind: "bigint" }],
  });
});

test("unsupported tuple shapes, indexing, mutation and destructuring stay refused", () => {
  rejects("export function f(p: [number, ...string[]]): number { return p[0]; }", /rest and variadic tuple elements are not supported/);
  rejects("export function f(p: [number, string?]): number { return p[0]; }", /optional tuple elements are not supported/);
  rejects("export function f(p: readonly [number, string], i: number): string { return p[i] as string; }", /tuple indexes must be integer literals/);
  rejects("export function f(p: readonly [number, string]): string { return p[5]!; }", /outside the fixed tuple length 2/);
  rejects("export function f(p: [number, string]): number { p[0] = 2; return p[0]; }", /mutation of a fixed tuple is not supported/);
  rejects("export function f(p: [number, string]): number { p.push(3); return p[0]; }", /mutation of a fixed tuple is not supported/);
  rejects("export function f(p: readonly [number, string]): number { const [...rest] = p; return rest.length; }", /rest tuple destructuring is not supported/);
  rejects("export function f(p: readonly [number, string]): number { const [a = 1] = p; return a; }", /default values in tuple destructuring are not supported/);
  rejects("export function f(p: [number, string]): number { return p.pop() as number; }", /mutation of a fixed tuple is not supported/);
  rejects("export function f(p: readonly [number, number]): number[] { return p.map(x => x + 1); }", /`\.map` is not supported on tuples yet/);
  rejects("export function f(p: readonly [number, string] | null): number { return p?.[0] ?? 0; }", /`\?\.\[\]` on a tuple is not supported yet/);
  rejects("export function f(p: readonly [{ x: number }]): number { const [{ x }] = p; return x; }", /only names, holes and nested fixed-tuple patterns are supported/);
  rejects("export function f(a: readonly [string], b: readonly [string]): boolean { return a === b; }", /on a tuple compares object identity, not value/);
  rejects("export function f(a: readonly [string], b: readonly [string]): boolean { return a !== b; }", /on a tuple compares object identity, not value/);
  rejects("export function f(p: readonly [number]): number { return p ? 1 : 0; }", /always truthy/);
  emits("export function f(p: readonly [number] | null): boolean { return Boolean(p); }", "Option.isSome");
  emits("export function f(p: readonly [number] | null): boolean { return p !== null; }", "Option.isNone");
  emits("export function f(p: readonly [number] | null): boolean { return p !== null && p[0] > 0; }", "match p with", "| some p_1 =>");
  // JavaScript keys objects by identity. A tuple erased to a primitive or
  // structural Lean product would silently turn that into value equality.
  rejects("export function f(m: Map<readonly [number], string>): number { return m.size; }", /tuple keys are not supported because JavaScript compares object keys by identity/);
  rejects("export function f(s: Set<readonly [readonly [number]]>): number { return s.size; }", /tuple keys are not supported because JavaScript compares object keys by identity/);
  emits("export function f(m: Map<number, string>): number { return m.size; }", "def a.f");
});

test("nullable values narrow through a match", () => {
  emits("export function f(a: number | null) { if (a === null) return 0; return a; }", "match a with", "| some a_1 =>");
  emits("export function f(a: number): number | null { return a; }", "Result.ok (some a)");
  emits("export function f(a: number | undefined) { return a === undefined ? 0 : a; }", "| none =>");
});

test("a null test on the wrong nullish value is rejected, not treated as null", () => {
  rejects("export function f(a: number | null) { if (a === undefined) return 0; return 1; }", /always false/);
  rejects("export function f(a: number | undefined) { if (a === null) return 0; return 1; }", /always false|TypeScript error/);
});

test("a null check narrows inside `&&`, `||` and ternary conditions", () => {
  emits("export function f(value: number, min?: number) { return (min !== undefined && value < min) ? min : value; }", "match min with", "| some min_1 =>");
  emits("export function f(a: number | null, b: number | null): number { return a != null && b != null ? a + b : 0; }", "| some a_1 =>", "| some b_1 =>");
  emits("export function f(value: number, min?: number) { if (!(min === undefined || value >= min)) { return min; } return value; }", "match min with");
  emits("export function f(value: number, min?: number) { const c = (min === undefined || value >= min) ? value : min; return c; }", "match min with");
});

test("`as` and `satisfies` are accepted where the value converts, refused otherwise", () => {
  emits("export function f(idx: number) { return (idx !== -1 ? idx : 0) as 0 | 1 | 2 | 3 | 4 | 5 | 6; }", "def a.f");
  emits("export function f(x?: number) { return (x as number) + 1; }", "Js.unwrap");
  emits("export function f(a: number) { return a satisfies number; }", "def a.f");
  emits("export function f() { return ([1, 2] satisfies number[]).length; }", "def a.f");
  emits("export function f() { const m = new Map() as Map<string, number>; return m.size; }", "def a.f");
  rejects("export function f(o: { x: number }) { return (o as { x: number, y: number }).y; }", /used as/);
  rejects("export function f() { const o = { x: 1 } as { x: number, y: number }; return o.y; }", /assertion on a literal/);
  // `{size: number}` is assignable but is no collection shape the model knows.
  rejects("export function f() { const s = new Set([1]) as { size: number }; return s.size; }", /assertion on a literal/);
  rejects("export function f(x?: number) { return (x as number | null) ?? 0; }", /trade `null` for `undefined`/);
  rejects("export function f(x: number | null) { return (x as number | undefined) ?? 0; }", /trade `null` for `undefined`/);
  emits("export function f(x?: number) { return (x as number | undefined) ?? 0; }", "def a.f");
  emits("export function f(x?: number) { return (x satisfies number | undefined) ?? 0; }", "def a.f");
});

test("assignment to an outer variable inside `every`/`some` is refused", () => {
  rejects("export function f(xs: number[]) { let bad = false; xs.every(x => { bad = x < 0; return true; }); return bad; }", /inside an array callback/);
  rejects("export function f(xs: number[]) { let bad = false; xs.some(x => { bad = true; return false; }); return bad; }", /inside an array callback/);
  rejects("export function f(xs: number[]) { let bad = false; const g = () => { bad = true; }; xs.every(g); return bad; }", /nested function/);
});

test("types the model can't represent exactly are rejected", () => {
  const cases = [
    ["export function f(a: symbol) { return 1; }", /type `symbol`/],
    ["interface A { x: number; g(): void } export function f(a: A) { return 1; }", /plain field/],
    ["export function f(...a: number[]) { return 1; }", /rest parameters/],
  ];
  for (const [source, pattern] of cases) rejects(source, pattern);
});

test("`extends` flattens into one record, and the base is still a different type", () => {
  emits("interface A { x: number } interface B extends A { y: number } export function f(a: B) { return a.x + a.y; }", "structure a.B where", "x : Js.Num", "y : Js.Num");
  rejects("interface A { x: number; g(): void } interface B extends A { y: number } export function f(a: B) { return a.y; }", /plain field/);
  rejects(`interface A { x: number } interface B extends A { y: number }
    function g(a: A) { return a.x; }
    export function f(b: B) { return g(b); }`, /not supported|different|record/);
});

test("a generic type is one structure with parameters, or one per use when it can't be", () => {
  const result = run(`interface Box<T> { value: T }
    export function f(a: Box<number>, b: Box<string>) { return a.value + b.value.length; }`);
  assert.equal([...result.source.matchAll(/structure a\.Box \(T : Type\) where/g)].length, 1, result.source);
  assert.ok(result.source.includes("(a : (_root_.a.Box Js.Num)) (b : (_root_.a.Box Js.Str))"), result.source);
  emits("interface Box<T> { value: T } export function f<T>(a: Box<T>) { return a.value; }", "(a : (_root_.a.Box T)) : Result T");
  emits("interface Page<T> { items: T[] } interface W<T> { page: Page<T> } export function f<T>(a: W<T>): Page<T> { return a.page; }",
    "page : (_root_.a.Page T)", "Result (_root_.a.Page T)");
  emits("interface L<T = number> { value: T } export function f(a: L) { return a.value; }", "(a : (_root_.a.L Js.Num))");
  rejects("interface B<T extends { id: string }> { value: T } export function f<T extends { id: string }>(a: B<T>) { return 1; }", /bound/);
  rejects("export function f<T>(a: { value: T }) { return a.value; }", /inline object type over a type parameter/);
  emits("type P<T> = { value: T; next: T | null }; export function f(a: P<string>) { return a.value; }", "next : (Option Js.Str)");
  emits("interface Box<T> { value: T } export function f(a: number): Box<number> { return { value: a }; }", "({ value := a } : (_root_.a.Box Js.Num))");
  emits("interface T<A> { value: A; next: T<A> | null } export function f(a: T<number>) { return 1; }", "next : (Option a.T_");
  emits("interface T<A> { value: A; next: T<A> | null } export function f(a: { t: T<number> }): number { return a.t.value; }", "next : (Option a.T_");
  emits("interface Box<A> { value: A } export function f(a: { b: Box<number> }): number { return a.b.value; }", "(_root_.a.Box Js.Num)");
  const tagged = run(`type R<T> = { kind: "ok"; value: T } | { kind: "err"; code: number };
    export function f(r: R<number>, d: number): number { switch (r.kind) { case "ok": return r.value; case "err": return d + r.code; } }`);
  assert.deepEqual(tagged.failures, {}, tagged.source);
  const described = tagged.signatures["a.ts::f"].params[0];
  assert.deepEqual([described.kind, described.args, described.variants[0].fields[0].type], ["tagged", [{ kind: "number" }], { kind: "number" }]);
  // A missing key and a present `undefined` are one `none`; `=== undefined` cannot tell them apart either.
  emits("interface S<T> { v?: T } export function f(s: S<number | undefined>) { return s.v === undefined; }", "v : (Option Js.Num)");
  emits("interface S<T> { v?: T } export function f(s: S<number>) { return s.v === undefined; }", "(s : (_root_.a.S Js.Num))");
  emits("interface S<T> { v?: T } export function f<T extends {}>(s: S<T>) { return s.v === undefined; }", "(s : (_root_.a.S T))");
  rejects("interface S<T> { v?: T } export function f<T>(s: S<T>) { return s.v === undefined; }", /wrapped twice/);
  rejects("interface S<T> { v: T | null } export function f<T>(s: S<T>) { return 1; }", /wrapped twice/);
  rejects(`type R<T extends { id: string }> = { kind: "ok"; value: T } | { kind: "err" };
    export function f<T extends { id: string }>(r: R<T>) { return 1; }`, /bound/);
});

test("data types from declaration files come in under the package's name", () => {
  const manifest = JSON.stringify({ name: "@acme/lib", version: "1.2.3" });
  const package_ = { "node_modules/@acme/lib/package.json": manifest,
    "node_modules/@acme/lib/index.d.ts": `export interface Base { id: string } export interface Item extends Base { price: number; note?: string }
      export type Mode = "on" | "off"; export declare class C { x: number; m(): void } export declare function g(a: number): number;` };
  const result = run(`import type { Item, Mode } from "@acme/lib";
    export function f(a: Item, m: Mode) { return m === "on" ? a.price : 0; }`, package_);
  assert.ok(result.source.includes("structure Proofci.Package._acme.lib.index.Item where"), result.source);
  assert.ok(result.source.includes("inductive Proofci.Package._acme.lib.index.Mode where"), result.source);
  assert.ok(result.source.includes("note : (Option Js.Str)"), result.source);
  assert.deepEqual(result.packages, { "@acme/lib": "1.2.3" });
  rejects(`import type { C } from "@acme/lib"; export function f(a: C) { return a.x; }`, /not supported/, package_);
  rejects(`import { g } from "@acme/lib"; export function f(a: number) { return g(a); }`, /no source/, package_);
});

test("a local declaration file can give a type but not a function", () => {
  const declared = { "b.d.ts": "export interface P { x: number } export function g(a: number): number;" };
  const result = run(`import type { P } from "./b"; export function f(a: P) { return a.x; }`, declared);
  assert.deepEqual(result.failures, {}, result.source);
  assert.ok(result.source.includes("x : Js.Num"), result.source);
  rejects(`import { g } from "./b"; export function f(a: number) { return g(a); }`, /no source/, declared);
});

test("structural typing can't smuggle one record in as another", () => {
  rejects(`interface A { x: number } interface B { x: number; y: number }
    function g(a: A) { return a.x; } export function f(b: B) { return g(b); }`, /is used as/);
});

test("JavaScript behavior the model doesn't cover is rejected", () => {
  const cases = [
    ["export function f(a: number) { return a == 1; }", /not supported/],
    ["export function f(a: symbol) { return a ? 1 : 0; }", /truthiness|type `symbol`/],
    ["export function f(a: number, b: boolean) { return a && b; }", /boolean/],
    ["export function f(a: number) { return a & 1; }", /not supported/],
    ["export function f(a: number) { return +a; }", /not supported/],
    ["export function f(a: number) { return Math.sqrt(a); }", /Math.sqrt/],
    ["export function f(a: number) { return typeof a; }", /not supported/],
    ["export function f(a: number) { return (a as any); }", /type assertions|`any`/],
    ["export function f(a: object) { return `${a}`; }", /template|not supported/],
  ];
  for (const [source, pattern] of cases) {
    rejects(source, pattern);
  }
});

test("reassigning a local makes a new name, so nothing is shadowed", () => {
  emits("export function f(a: number) { let b = 0; b += a; b = b + 1; return b; }", "let b_1 ←", "let b_2 ←");
  emits("export function f(a: number) { a = a + 1; return a; }", "let a_1 ←");
  emits("export function f(a: number) { let b = a; b++; b--; return b; }", "Js.add b", "Js.sub b_1");
});

test("branches that don't return join the code after them", () => {
  emits("export function f(a: number) { let r = a; if (r > 9) { r = 9; } return r + 1; }", "let r_2 ← if", "Js.add r_2");
  emits(`export function f(a: number | null) { let t = 0; if (a !== null) { t = a; } return t; }`, "let t_2 ← do", "match a with");
});

test("a branch that leaves makes no join", () => {
  emits("export function f(a: number) { if (a < 0) throw new RangeError('x'); return a; }", "Result.fail .panic");
  const { source } = run("export function f(a: number) { if (a < 0) return 1; return a; }");
  assert.ok(!source.includes("← if"), source);
});

test("loops use Aeneas's loop, with the changed variables as state", () => {
  emits("export function f(n: number) { let s = 0; for (let i = 0; i < n; i++) { s += i; } return s; }",
    "Aeneas.Std.loop", "(i_1, s_1)", ".cont (i_2, s_2)", ".done s_1");
  emits("export function f(n: number) { let i = 0; while (i < n) { i += 1; } return i; }", ".cont i_2");
});

test("a counter stays out of what the code after a for loop sees", () => {
  const { source } = run("export function f(n: number) { let s = 0; for (let i = 0; i < n; i++) { s += 1; } return s; }");
  assert.ok(source.includes("Result (Js.Num))"), source);
});

test("break, continue and return inside loops", () => {
  emits("export function f(n: number) { let i = 0; while (true) { if (i > n) break; i += 1; } return i; }", ".done i_1");
  emits("export function f(n: number) { for (let i = 0; i < n; i++) { if (i === 3) return i; } return -1; }",
    ".done (.inl", ".done (.inr", "Sum (Js.Num)");
  emits("export function f(n: number) { let s = 0; for (let i = 0; i < n; i++) { if (i === 3) continue; s += i; } return s; }", "Js.add i_1");
});

test("a block's declarations end with the block", () => {
  emits("export function f(a: number) { const b = a; { const b = 2; if (b > a) { throw new Error('x'); } } return b; }", "let b_1 ←");
  rejects("export function f(a: number) { const b = 1; { const b = 2; if (a > b) { return a; } } return b; }", /nested block/);
});

test("a void function can be called for what it throws", () => {
  emits(`function check(a: number): void { if (a < 0) throw new Error("x"); }
    export function f(a: number) { check(a); return a; }`, "_root_.a.check a", "Result.ok ()");
});

test("catch runs for throws, and can't see what it can't model", () => {
  emits("function g(a: number): number { return a; } export function f(a: number) { try { return g(a); } catch { return 0; } }", "Js.attempt");
  rejects("export function f(a: number) { try { return a; } catch (e) { throw e; } }", /caught value|only `throw new/);
  rejects("export function f(a: number) { let b = 0; try { b = 1; throw new Error(); } catch { return b; } }", /inside `try`/);
  rejects("export function f(a: number) { try { return a; } finally { } }", /finally/);
});

test("only what can be modelled can be thrown", () => {
  rejects("export function f(a: number) { throw a; }", /throw new/);
  rejects("export function f(a: number) { throw \"bad\"; }", /throw new/);
  emits("export function f(size: number) { if (size <= 0) { throw new RangeError(`Invalid size: ${size.toString()}`); } return size; }", "panic");
  emits("export function f(a: number) { throw new Error(`${String(a)} ${Math.abs(a)}`); }", "panic");
  rejects("export function f() { const xs = [1]; throw new Error(String(xs.push(2))); }", /write inside a thrown/);
  rejects("export function f(a: number) { let b = 0; throw new Error(`${b = 1}`); }", /write inside a thrown/);
  // A call the model doesn't see — a project function, an outside one, a
  // lookalike method — can run an effect or never return, so it stays refused.
  rejects("function g() { return 1; } export function f(a: number) { throw new Error(String(g())); }", /call inside a thrown/);
  rejects("interface L { format(x: number): string } declare const logger: L; export function f(a: number) { throw new Error(logger.format(a)); }", /call inside a thrown/);
  emits("export function f(a: number) { throw new Error(a.toExponential().padStart(2)); }", "panic");
  rejects("export function f(a: number) { throw new Error(`${Date.now()}`); }", /call inside a thrown/);
  // `String`/`JSON.stringify` on an object run `toString`/`toJSON` — user code.
  rejects("export function f(o: { x: number }) { throw new Error(String(o)); }", /call inside a thrown/);
  rejects("export function f(o: { x: number }) { throw new Error(JSON.stringify(o)); }", /call inside a thrown/);
  emits("export function f(a: number, n?: number) { throw new Error(`${String(n)} ${a}`); }", "panic");
  emits("export function f(size: 0 | 1 | 2) { throw new RangeError(`Invalid size: ${size.toString()}`); }", "panic");
  // An object in a coercion position runs `toString`/`valueOf` — user code.
  rejects("export function f(o: { x: number }) { throw new Error(`bad ${o}`); }", /non-primitive value inside a thrown/);
  rejects('export function f(o: { x: number }) { throw new Error("bad " + o); }', /non-primitive value inside a thrown/);
  // Object arguments the constructor only stores, and null checks on objects, aren't coercions.
  emits('export function f(a: number) { throw new Error("bad", { cause: a }); }', "panic");
  emits('export function f(a: number) { throw new AggregateError([new Error("x")], "bad"); }', "panic");
  emits('export function f(o: { x: number }) { throw new Error(`bad ${o == null}`); }', "panic");
  // A variable argument can run a getter or an iterator when the constructor reads it.
  rejects('declare const opts: { cause: number }; export function f(a: number) { throw new Error("bad", opts); }', /non-primitive value inside a thrown/);
  // A user error class's constructor can write to module state or call effects.
  emits("class E extends Error {} export function f(a: number) { throw new E(); }", "panic");
  emits('class E extends Error { code = 1; constructor(a: number) { super("e"); } } export function f(a: number) { throw new E(a); }', "panic");
  emits('class E extends Error { readonly code: string; constructor(code: string, message: string) { super(message); this.name = "E"; this.code = code; Object.setPrototypeOf(this, E.prototype); } } export function f(a: number) { throw new E("bad", "no"); }', "panic");
  emits('class E extends Error { constructor(message: string) { super(message); this.name = "E"; } } export function f(a: number) { throw new E("no"); }', "panic");
  {
    const positive = run('import { denominator } from "./b.ts"; class E extends Error { constructor(m: string) { super(m); this.name = "E"; } } export function f(name: string): void { throw new E(`${name} must be between 0 and ${denominator}`); }',
      { "b.ts": "export const denominator = 10000;" });
    assert.deepEqual(positive.failures, {}, positive.source);
    assert.ok(positive.source.includes("panic"), positive.source);
  }
  emits('class B extends Error { code = 1; } class E extends B {} export function f(a: number) { throw new E(); }', "panic");
  emits('class E extends Error { constructor(m: string) { super(m); this.name = String((m === "" ? "E" : m) as string); } } export function f(a: number) { throw new E("no"); }', "panic");
  emits('class E extends Error { constructor() { super(); this.name = String(BigInt(1)); } } export function f(a: number) { throw new E(); }', "panic");
  emits('const denominator = 10000; const half = denominator / 2; class E extends Error { constructor(m: string) { super(`${m}/${half}`); } } export function f(a: number) { throw new E("no"); }', "panic");
  rejects('class E extends Error { set code(v: string) {} constructor(m: string) { super(m); this.code = "x"; } } export function f(a: number) { throw new E("x"); }', /subclass whose constructor/);
  rejects('class E extends Error { get code(): string { return "x"; } constructor(m: string) { super(m); this.code = "x"; } } export function f(a: number) { throw new E("x"); }', /subclass whose constructor|TypeScript error/);
  rejects('class B extends Error { set code(v: string) {} } class E extends B { constructor(m: string) { super(m); this.code = "x"; } } export function f(a: number) { throw new E("x"); }', /subclass whose constructor/);
  rejects('class B extends Error { get code(): string { return "x"; } } class E extends B { constructor(m: string) { super(m); this.code = "x"; } } export function f(a: number) { throw new E("x"); }', /subclass whose constructor|TypeScript error/);
  rejects('const key = "code" as const; class E extends Error { [key] = "x"; constructor(m: string) { super(m); } } export function f(a: number) { throw new E("x"); }', /subclass whose constructor/);
  rejects('class B extends Error { set code(v: string) {} } class E extends B { constructor(m: string, public code: string) { super(m); } } export function f(a: number) { throw new E("x", "y"); }', /subclass whose constructor|TypeScript error/);
  rejects('let calls = 0; class B extends Error { constructor() { super("err"); this.name = "B"; } } class E extends B { set name(v: string) { calls++; } } export function f(a: number): void { throw new E(); }', /subclass whose constructor/);
  rejects('class G extends Error { set code(v: string) {} } class B extends G { constructor(m: string) { super(m); this.code = "x"; } } class E extends B {} export function f(a: number) { throw new E("x"); }', /subclass whose constructor/);
  rejects('class E extends Error { constructor(m: string) { super(m); this.__proto__ = E.prototype; } } export function f(a: number) { throw new E("x"); }', /subclass whose constructor|TypeScript error/);
  rejects('import { Object } from "./b.ts"; class E extends Error { constructor(m: string) { super(m); this.name = "E"; Object.setPrototypeOf(this, E.prototype); } } export function f(a: number) { throw new E("x"); }', /subclass whose constructor|TypeScript error|not supported/,
    { "b.ts": "export const Object = { setPrototypeOf(value: object, prototype: object): void {} };" });
  rejects('class E extends Error { constructor(m: string, Object: { setPrototypeOf(value: object, prototype: object): void }) { super(m); Object.setPrototypeOf(this, E.prototype); } } export function f(a: number) { throw new E("x", Object); }', /subclass whose constructor/);
  rejects('class E extends Error { constructor(m: string, BigInt: (x: number) => number) { super(m); this.name = String(BigInt(1)); } } export function f(a: number) { throw new E("x", Number); }', /subclass whose constructor/);
  rejects('class E extends Error { readonly code: string; constructor(m: string) { super(m); this.code = "x"; Object.setPrototypeOf(this, Error.prototype); } } export function f(a: number) { throw new E("x"); }', /subclass whose constructor/);
  rejects('let n = 0; class E extends Error { readonly code: string; constructor(m: string) { super(m); this.code = `${n++}`; } } export function f(a: number) { throw new E("x"); }', /subclass whose constructor/);
  rejects('let calls = 0; const o = { get x(): string { calls++; return "x"; } }; class E extends Error { constructor(m: string) { super(m); this.name = o.x; } } export function f(a: number) { throw new E("x"); }', /subclass whose constructor/);
  rejects('let calls = 0; const o = { get x(): string { calls++; return "x"; } }; class E extends Error { constructor() { super(o.x); } } export function f(a: number) { throw new E(); }', /subclass whose constructor/);
  rejects('let calls = 0; const o = { get msg(): string { calls++; return "m"; } }; class E extends Error { constructor(m: string) { super(m); this.name = "E"; } } export function f(a: number): void { throw new E(o.msg); }', /subclass whose constructor/);
  rejects('let calls = 0; const o = { get msg(): string { calls++; return "m"; } }; class B extends Error { constructor(m: string) { super(m); this.name = "B"; } } class E extends B {} export function f(a: number): void { throw new E(o.msg); }', /subclass whose constructor/);
  rejects('let calls = 0; const o = { toString() { calls++; return "x"; } }; class E extends Error { constructor() { super(); this.name = String(true ? o as unknown as string : "x"); } } export function f(a: number): void { throw new E(); }', /subclass whose constructor/);
  rejects('let calls = 0; const o = { toString() { calls++; return "x"; } }; class B extends Error { constructor() { super(); this.name = String(true ? o as unknown as string : "x"); } } class E extends B {} export function f(a: number): void { throw new E(); }', /subclass whose constructor/);
  rejects('let calls = 0; const o = { toString() { calls++; return "x"; } }; const x = true ? o as unknown as string : "x"; class E extends Error { constructor() { super(); this.name = String(x); } } export function f(a: number): void { throw new E(); }', /subclass whose constructor/);
  rejects('let calls = 0; const o = { valueOf() { calls++; return 1; } }; class E extends Error { constructor() { super(); this.name = String((o as unknown as number) + 1); } } export function f(a: number): void { throw new E(); }', /subclass whose constructor/);
  rejects('let calls = 0; const o = { valueOf() { calls++; return 1; } }; class B extends Error { constructor() { super(); this.name = String((o as unknown as number) + 1); } } class E extends B {} export function f(a: number): void { throw new E(); }', /subclass whose constructor/);
  rejects('let calls = 0; const o = { get msg(): string { calls++; return "m"; } }; class E extends Error { constructor(m: string = o.msg) { super(m); } } export function f(a: number): void { throw new E(); }', /subclass whose constructor/);
  rejects('let calls = 0; const o = { get msg(): string { calls++; return "m"; } }; class B extends Error { constructor(m: string = o.msg) { super(m); } } class E extends B {} export function f(a: number): void { throw new E(); }', /subclass whose constructor/);
  rejects('let n = 0; class E extends Error { constructor({ x = n++ }: { x?: number }) { super(); this.name = "x"; } } export function f(a: number): void { throw new E({}); }', /subclass whose constructor/);
  rejects('let n = 0; class B extends Error { constructor({ x = n++ }: { x?: number }) { super(); } } class E extends B {} export function f(a: number): void { throw new E({}); }', /subclass whose constructor/);
  rejects('let n = 0; class E extends Error { constructor({ x }: { x?: number }) { super(); this.name = "x"; } } export function f(a: number): void { throw new E({}); }', /subclass whose constructor/);
  rejects('let n = 0; function dec(c: any, ctx: any) { ctx.addInitializer(() => n++); } class E extends Error { @dec msg = "hi"; constructor() { super(); this.name = "x"; } } export function f(a: number): void { throw new E(); }', /subclass whose constructor/);
  rejects('let n = 0; function dec(c: any, ctx: any) { ctx.addInitializer(() => n++); } class B extends Error { @dec msg = "hi"; constructor() { super(); } } class E extends B {} export function f(a: number): void { throw new E(); }', /subclass whose constructor/);
  rejects('let n = 0; function dec(c: any, ctx: any) { ctx.addInitializer(() => n++); } @dec class E extends Error { constructor() { super(); this.name = "x"; } } export function f(a: number): void { throw new E(); }', /subclass whose constructor/);
  rejects('let n = 0; const xs = [1]; Object.defineProperty(xs, "0", { get() { n++; return 4; } }); class E extends Error { constructor() { super(); this.name = String(xs[0]); } } export function f(a: number): void { throw new E(); }', /subclass whose constructor/);
  rejects('let n = 0; const xs = [1]; Object.defineProperty(xs, "0", { get() { n++; return 4; } }); class B extends Error { constructor() { super(); this.name = String(xs[0]); } } class E extends B {} export function f(a: number): void { throw new E(); }', /subclass whose constructor/);
  rejects('let n = 0; const xs = [1]; Object.defineProperty(xs, "0", { get() { n++; return 4; } }); class E extends Error { msg = String(xs[0]); constructor() { super(); } } export function f(a: number): void { throw new E(); }', /subclass whose constructor/);
  rejects('let n = 0; const xs = [1]; Object.defineProperty(xs, "0", { get() { n++; return 4; } }); class B extends Error { msg = String(xs[0]); constructor() { super(); } } class E extends B {} export function f(a: number): void { throw new E(); }', /subclass whose constructor/);
  rejects('let n = 0; const xs = [1]; Object.defineProperty(xs, "0", { get() { n++; return 4; } }); class E extends Error { static msg = String(xs[0]); constructor() { super(); } } export function f(a: number): void { throw new E(); }', /subclass whose constructor/);
  rejects('let n = 0; const xs: [string] = ["x"]; Object.defineProperty(xs, "0", { get() { n++; return "x"; } }); class E extends Error { constructor() { super(...xs); } } export function f(a: number): void { throw new E(); }', /subclass whose constructor/);
  rejects('let n = 0; const xs: [string] = ["x"]; Object.defineProperty(xs, "0", { get() { n++; return "x"; } }); class E extends Error { constructor() { super("x"); this.name = String(...xs); } } export function f(a: number): void { throw new E(); }', /subclass whose constructor/);
  rejects('let n = 0; class C { static [Symbol.hasInstance](x: unknown) { n++; return false; } } class E extends Error { constructor() { super(); this.name = String({} instanceof C); } } export function f(a: number): void { throw new E(); }', /subclass whose constructor/);
  rejects('let n = 0; const o = { toString() { n++; return "x"; } }; class E extends Error { constructor() { super(); this.name = String(o as unknown as string); } } export function f(a: number): void { throw new E(); }', /subclass whose constructor/);
  rejects('let n = 0; const o = { toString() { n++; return "x"; } }; class E extends Error { constructor() { super(); this.name = String(typeof ({ [o as any]: 1 })); } } export function f(a: number): void { throw new E(); }', /subclass whose constructor/);
  rejects('let n = 0; const o = { toString() { n++; return "x"; } }; class E extends Error { constructor() { super(); this.name = String(typeof class { [o as any]() {} }); } } export function f(a: number): void { throw new E(); }', /subclass whose constructor/);
  rejects('let n = 0; const o = new Proxy({}, { has() { n++; return true; } }) as { x?: string }; class E extends Error { constructor() { super(); this.name = String("x" in o); } } export function f(a: number): void { throw new E(); }', /subclass whose constructor/);
  rejects('let n = 0; function tag(parts: TemplateStringsArray): string { n++; return "x"; } class E extends Error { constructor() { super(); this.name = tag`x`; } } export function f(a: number): void { throw new E(); }', /subclass whose constructor/);
  rejects('let n = 0; class E extends Error { constructor() { super(); this.name = String(typeof class { static { n++; } }); } } export function f(a: number): void { throw new E(); }', /subclass whose constructor/);
  rejects('class E extends Error { constructor(m: string) { super(m); this.name = this.message; } } export function f(a: number) { throw new E("x"); }', /subclass whose constructor/);
  rejects('declare class B extends Error {} class E extends B {} export function f(a: number): void { throw new E(); }', /subclass whose constructor/);
  rejects('import { B } from "./b"; class E extends B {} export function f(a: number): void { throw new E(); }', /outside the translated package|subclass whose constructor/,
    { "b.d.ts": "export declare class B extends Error {}" });
  rejects('class E extends Error { constructor(o: { x: number }) { super("e"); } } export function f(o: { x: number }) { throw new E(o); }', /subclass whose constructor/);
  rejects('let n = 0; class E extends Error { constructor() { super("e"); n++; } } export function f(a: number) { throw new E(); }', /subclass whose constructor/);
  rejects('declare function g(): void; class E extends Error { constructor() { super("e"); g(); } } export function f(a: number) { throw new E(); }', /subclass whose constructor/);
  rejects('class E extends Error { constructor() { const m = "e"; super(m); } } export function f(a: number) { throw new E(); }', /subclass whose constructor/);
  rejects('class E extends Error { constructor(a = Date.now()) { super("e"); } } export function f(a: number) { throw new E(); }', /subclass whose constructor/);
  rejects('class E extends Error { constructor() { super(new E() ? "a" : "b"); } } export function f(a: number) { throw new E(); }', /subclass whose constructor/);
  emits("export function f(a: number) { throw new Error(String(Symbol(\"id\"))); }", "panic");
  // The `extends` chain runs too: a parent's constructor and initialisers are checked.
  emits('class E extends Error {} class F extends E { constructor(m: string) { super(m); } } export function f(a: number) { throw new F("x"); }', "panic");
  rejects('let n = 0; class Base { constructor(m: string) { n++; } } class E extends Base { constructor(m: string) { super(m); } } export function f(a: number) { throw new E("x"); }', /subclass whose constructor/);
  // A `*Error` name only counts as built-in when it is the lib declaration.
  rejects('declare function g(): void; class RangeError { constructor() { g(); } } export function f(a: number) { throw new RangeError(); }', /subclass whose constructor/);
  rejects('declare function g(): void; class Error { constructor() { g(); } } export function f(a: number) { throw new Error(); }', /subclass whose constructor/);
  // `AggregateError` iterates its first argument: a list or an array, not a user iterable.
  emits('declare const es: Error[]; export function f(a: number) { throw new AggregateError(es, "bad"); }', "panic");
  emits('declare const es: Error[]; export function f(a: number) { throw new AggregateError([...[new Error("x")]], "bad"); }', "panic");
  rejects('declare const es: Error[]; export function f(a: number) { throw new AggregateError([...es, new Error("x")], "bad"); }', /non-primitive value inside a thrown/);
  emits('interface I { tag: string } class E extends Error implements I { tag = "e"; constructor(m: string) { super(m); } } export function f(a: number) { throw new E("x"); }', "panic");
  emits('class E extends globalThis.Error {} export function f(a: number) { throw new E(); }', "panic");
  emits('export function f(a: number) { throw new Error("bad", { cause: a } satisfies { cause: number }); }', "panic");
  rejects('let n = 0; export function f(a: number) { throw new Error("bad", { get cause() { return n; } }); }', /non-primitive value inside a thrown/);
  rejects('declare const it: Iterable<Error>; export function f(a: number) { throw new AggregateError([...it], "bad"); }', /non-primitive value inside a thrown/);
  rejects('declare const it: Iterable<number>; export function f(a: number) { throw new AggregateError(it, "bad"); }', /non-primitive value inside a thrown/);
  rejects('declare class Foo { constructor(o: { x: number }); } export function f(o: { x: number }) { throw new Error(String(new Foo(o))); }', /call inside a thrown/);
});

test("error initialization checks shared constants once and refuses cycles", t => {
  const binding = t.mock.method(Scope.prototype, "errorPrimitiveBinding");
  const levels = 9;
  const chain = Array.from({ length: levels }, (_, i) => `const x${i + 1} = x${i} + x${i};`).join("\n");
  const throwing = `class E extends Error { constructor() { super(); this.name = String(x${levels}); } }
    export function f(): void { throw new E(); }`;
  emits(`const x0 = 1; ${chain} ${throwing}`, "panic");
  assert.ok(binding.mock.callCount() <= 2 * levels + 1);
  rejects(`const x0: number = x${levels}; ${chain} ${throwing}`, /subclass whose constructor|TypeScript error/);
});

test("writes that could reach shared state are rejected", () => {
  rejects("interface A { x: number } export function f(a: A) { a.x = 1; return a; }", /shared with the caller/);
  rejects("let c = 0; export function f(a: number) { c = a; return a; }", /module-level/);
  rejects("export function f(a: number) { var b = a; return b; }", /var/);
  rejects("export function f(a: number) { let b = 0; [1].length; const g = () => { b = 1; }; return b; }", /nested function/);
  rejects("export function f(a: number | null) { if (a !== null) { a = null; } return 1; }", /own null check/);
  rejects("export function f(a: number) { let b = 0; const c = (b = 1); return c; }", /not supported/);
  rejects("export function f(a: number) { let b = 0; return b++; }", /not supported/);
  rejects("export function f(a: number) { let b = 1; b **= 2; return b; }", /operator/);
});

test("arrays are lists, and reading past the end is undefined", () => {
  emits("export function f(xs: number[]) { return xs[0]; }", "Js.at_ xs", "Option");
  emits("export function f(xs: readonly number[]) { return xs.length; }", "Js.len xs");
  emits("export function f(xs: number[]) { return [...xs, 1]; }", "xs ++ [");
  emits("export function f(xs: number[], i: number) { return xs[i] === 3; }", "= some");
  emits("export function f(xs: number[]) { return xs[0]!; }", "Js.unwrap");
});

test("for...of walks a copy of the list it started with", () => {
  emits("export function f(xs: number[]) { let s = 0; for (const x of xs) { s += x; } return s; }", "| [] =>", "| x :: tmp");
});

test("callbacks become functions, in the order JavaScript runs them", () => {
  emits("export function f(xs: number[]) { return xs.map(x => x + 1); }", "Js.map (fun (x : Js.Num) => do");
  emits("export function f(xs: number[]) { return xs.filter(x => { if (x > 0) return true; return false; }); }", "Js.filter");
  emits("export function f(xs: number[]) { return xs.reduce((a, b) => a + b, 0); }", "Js.reduce");
});

test("callbacks that would see more than the model passes are rejected", () => {
  rejects("export function f(xs: number[]) { return xs.map((x, i) => x + i); }", /exactly 1/);
  rejects("function g(x: number) { return x; } export function f(xs: number[]) { return xs.map(g); }", /inline function/);
  rejects("export function f(xs: number[]) { return xs.reduce((a, b) => a + b); }", /initial value/);
  rejects("export function f(xs: number[]) { let s = 0; const ys = xs.map(x => { s += x; return x; }); return s; }", /nested function/);
});

test("an in-place change needs a value nobody else can see", () => {
  const shared = [
    ["the caller's array", "export function f(xs: number[]) { xs.push(1); return xs; }", /shared with the caller/],
    ["an alias of a parameter", "export function f(xs: number[]) { const y = xs; y.push(1); return y; }", /must start as a new/],
    ["a second name", "export function f() { const a: number[] = []; const b = a; a.push(1); return b; }", /passed around or stored/],
    ["storing it", "interface B { a: number[] } export function f() { const a: number[] = []; const b: B = { a }; a.push(1); return b; }", /passed around or stored/],
    ["passing it on", "function g(a: number[]) { return a; } export function f() { const a: number[] = []; const b = g(a); a.push(1); return b; }", /passed around or stored/],
    ["an element", "interface L { n: number } export function f(xs: L[]) { for (const x of xs) { x.n = 1; } return xs; }", /element of an array|shared/],
    ["a field holding an array", "interface B { a: number[] } export function f(b: B) { const a = b.a; a.push(1); return b; }", /must start as a new/],
    ["a nested field", "interface B { a: number[] } export function f() { const b: B = { a: [] }; b.a.push(1); return b; }", /nested/],
    ["reassigned from outside", "export function f(xs: number[]) { let a: number[] = []; a = xs; a.push(1); return xs; }", /must start as a new/],
    ["while looping over it", "export function f() { const a = [1]; for (const x of a) { a.push(x); } return a; }", /looping over/],
    ["a result that can't be used yet", "export function f() { const a = [1]; return a.push(2); }", /own statement/],
  ];
  for (const [what, source, pattern] of shared) {
    const reason = failure(source);
    assert.ok(reason, `accepted ${what}`);
    assert.match(reason, pattern, what);
  }
});

test("a new array can change freely", () => {
  emits("export function f(xs: number[]) { const a = xs.slice(); a.push(1); return a; }", "a ++ [");
  emits("export function f() { const a = [1, 2]; a[0] = 5; return a; }", "Js.setAt");
  emits("interface P { x: number } export function f() { const p: P = { x: 1 }; p.x = 2; return p; }", "with x :=");
  emits("export function f(n: number) { const a: number[] = []; for (let i = 0; i < n; i++) { a.push(i); } return a.length; }", "a_2");
});

test("strings are code units, and text the model can't handle is rejected", () => {
  emits(`export function f(a: string) { return a + "x"; }`, `a ++ (js!"x")`);
  emits("export function f(a: string, n: number) { return `${a}:${n}`; }", "Js.numStr n");
  emits("export function f(a: string) { return a.length; }", "Js.len a");
  emits(`export function f(a: string) { return "😀" + a; }`, "[55357, 56832]");
  emits(`export function f(a: string, b: string) { return a === b || a < b; }`, "Js.strLt a b");
  rejects(`export function f(a: string) { return a.match(/x/); }`, /not supported/);
  rejects(`export function f(a: string) { return a.replace(/x{2}/, "y"); }`, /regular expression/);
  rejects(`export function f(a: string, b: number) { return a + b; }`, /string and another type/);
  rejects(`export function f(a: string) { return a.localeCompare("b"); }`, /not supported on strings/);
});

test("a string-literal union stays an enum where the types say so", () => {
  emits(`type S = "a" | "b"; export function f(s: S): S { return s === "a" ? "b" : "a"; }`, ".a");
  emits(`type S = "a" | "b"; export function f(): S { return "a"; }`, "(.a :");
  emits(`export function f(a: string) { return a === "x"; }`, `a = (js!"x")`);
});

test("maps and sets are owned, and their keys are compared by value", () => {
  emits(`export function f(xs: string[]) { const m = new Map<string, number>();
    for (const x of xs) { m.set(x, (m.get(x) ?? 0)); } return m.size; }`.replace("(m.get(x) ?? 0)", "1"), "Js.dictSet", "([] : (Js.Dict Js.Str Js.Num))");
  emits("export function f(m: Map<number, string>, k: number) { return m.has(k) ? m.get(k) : undefined; }", "Js.dictHas");
  emits("export function f(xs: number[]) { const s = new Set<number>(); for (const x of xs) { s.add(x); } return s.size; }", "Js.setAdd");
  rejects("export function f(m: Map<number, number>) { m.set(1, 2); return m; }", /shared with the caller/);
  rejects("interface L { n: number } export function f(m: Map<L, number>) { return 1; }", /keys/);
  rejects("export function f() { return new Map([[1, 2]]); }", /empty/);
  rejects("export function f() { const m = new Map<number, number>(); return m.set(1, 2); }", /own statement/);
});

test("a class that looks like Map is not treated as one", () => {
  rejects("class Map { set(a: number) { return a; } } export function f(m: Map) { return m.set(1); }", /type `Map`/);
});

test("parameters can be optional, defaulted or destructured", () => {
  emits("export function f(a?: number) { return a === undefined ? 0 : a; }", "(Option Js.Num)");
  emits("export function f(a = 2) { return a; }", "a_arg", "| none => do");
  emits("export function f({ x, y: z }: { x: number; y: number }) { return x + z; }", "arg0.x", "arg0.y");
  emits("function g(a: number, b = 1) { return a + b; } export function f(a: number) { return g(a) + g(a, 2); }", "none", "(some ");
});

test("undefined parameters, defaults and returns keep JavaScript's boundary", () => {
  emits("export function f(a?: number): number { if (typeof a === \"undefined\") return 0; return a + 1; }", "match a with", "| some a_1 =>");
  emits("export function f(a?: number): number { return typeof a !== \"undefined\" && a > 0 ? a + 1 : 0; }", "match a with", "a_1.val > 0");
  emits("export function f(x: boolean | null, y: boolean | null = true): number { return y === null ? 0 : x === null ? 1 : y ? 2 : 3; }", "if y_1 = true then");
  emits("function g(a: number, b: number | null = 1): number { return b === null ? 0 : a; } export function f(x?: number): number { return g(1, x); }", "Option.map (fun value => some value)");
  emits("export function f(a: number): undefined { return undefined; }", "Result Unit", "Result.ok ()");
  emits("export function f(a: number): number | undefined { return a > 0 ? a : undefined; }", "Result (Option Js.Num)", "Result.ok none");

  const nested = run("export function f(x: number | null, y: number | null = 5): number { return y === null ? 0 : x === null ? 1 : x + y; }");
  assert.deepEqual(nested.failures, {}, nested.source);
  assert.deepEqual(nested.signatures["a.ts::f"].params[1], {
    kind: "optional", nothing: "undefined",
    inner: { kind: "optional", nothing: "null", both: false, inner: { kind: "number" } },
  });
  assert.ok(nested.source.includes("(y_arg : (Option (Option Js.Num)))"), nested.source);
  assert.ok(nested.source.includes("Result.ok (some (Js.lit (5)))"), nested.source);

  const nullableOptional = run("export function f(b?: number | null): number { return b ?? 0; }");
  assert.deepEqual(nullableOptional.failures, {}, nullableOptional.source);
  assert.equal(nullableOptional.signatures["a.ts::f"].params[0].both, true);
  rejects("export function f(b?: number | null): number { return b === undefined ? 0 : 1; }", /tell `null` from `undefined`|cannot tell apart/);
  rejects("export function f(b?: number | null): number { return typeof b === \"undefined\" ? 0 : 1; }", /can't tell `null` from `undefined`/);
  emits("export function f(a: undefined): boolean { return typeof a === \"undefined\"; }", "true = true");
  emits("export function f(a: undefined): boolean { return typeof a !== \"undefined\"; }", "false = true");
  rejects("export function f(a?: number): number { if (a !== undefined && typeof a === \"undefined\") return 0; return a ?? 1; }", /type includes `undefined`/);
});

test("optional field and chain narrowing use the narrowed value", () => {
  emits("interface A { x?: number; y: number } export function f(o: A): number { return o.x !== undefined && o.x > 0 ? o.x + o.y : o.y; }", "match o.x with", "tmp2.val > 0");
  emits("interface A { x?: number } export function f(o: A | undefined): number { return o?.x !== undefined && o.x > 0 ? o.x : 0; }", "Option.bind o", "Js.unwrap o");
  emits("interface A { x?: number } export function f(o: A | undefined): number { if (o !== undefined) { return o?.x !== undefined ? o.x + 1 : 0; } return -1; }", "match o with", "match o_1.x with");
  emits("export function f(b: boolean, a?: number): number { const o: { x?: number } = { x: a }; if (o.x !== undefined) { if (b) o.x = undefined; return o.x === undefined ? 0 : o.x + 1; } return 2; }", "match o_2.x with");
});

test("a null-capable argument into a defaulted parameter is refused; `f.last` data keeps `null`", () => {
  // `undefined` does take the JavaScript default, so it stays supported.
  emits("function g(a: number, b: number | null = 1) { return a; } export function f(a: number) { return g(a, undefined); }", "none");
  // `?` (no default) keeps `null` too: `none` is the model's nullable encoding,
  // and nothing substitutes a value for it.
  emits("function g(a: number, b?: number | null) { return b ?? a; } export function f(a: number) { return g(a, null); }", "none");
  rejects("function g(a: number, b: number | null = 1) { return a; } export function f(a: number) { return g(a, null); }", /`null` argument where the parameter has a default/);
  rejects("function g(a: number, b: number | null = 1) { return a; } export function f(x: number | null) { return g(1, x); }", /`null` argument where the parameter has a default/);
  const constructs = JSON.parse(readFileSync(join(dirname(fileURLToPath(import.meta.url)),
    "..", "docs", "skills", "proofci", "constructs.json"), "utf8"));
  const files = constructs.refused.find(e => e.files?.["purry.ts"])?.files;
  // `g(7)(null)`: the `null` is data to the returned function, not an argument
  // into a defaulted parameter — the `g.last` wrapper's data slot is nullable.
  const lastCall = run(`import { purry } from "./purry";
export function g(data: number | null, n: number): number;
export function g(n: number): (data: number | null) => number;
export function g(dataOrN: number | null, n?: number): unknown {
  return purry(gImpl, [...arguments]);
}
function gImpl(data: number | null, n: number): number { return n; }
export function f(): number { return g(7)(null); }`, files);
  assert.deepEqual(lastCall.failures, {});
  assert.ok(lastCall.source.includes(".last"), lastCall.source);
  // `g()(null)`: the omitted optional capture takes a `none` slot and the `null`
  // still lands on the data slot — not shifted into the capture's position.
  const omittedCapture = run(`import { purry } from "./purry";
export function g(data: number | null, n: number): number;
export function g(n?: number): (data: number | null) => number;
export function g(dataOrN: number | null, n?: number): unknown {
  return purry(gImpl, [...arguments]);
}
function gImpl(data: number | null, n: number): number { return n ?? 0; }
export function f(): number { return g()(null); }`, files);
  assert.deepEqual(omittedCapture.failures, {});
  assert.ok(omittedCapture.source.includes(".last"), omittedCapture.source);
});

test("optional fields read as options, and a literal may omit them", () => {
  emits("interface A { x?: number; y: number } export function f(): A { return { y: 1 }; }", "x := none");
  emits("interface A { x?: number; y: number } export function f(a: A) { return a.x === undefined ? 0 : a.x + 1; }", "match a.x with");
  emits("interface A { x: number | null } export function f(a: A) { if (a.x !== null) { return a.x; } return 0; }", "| some tmp1 =>");
  rejects("interface A { x?: number } export function f(a: A) { return a.x === null ? 0 : 1; }", /always false|TypeScript error/);
  emits("interface A { x: number | null } export function f() { let a: A = { x: 1 }; if (a.x !== null) { a = { x: null }; return a.x; } return 0; }", "a_1");
});

test("inline object types are one type per shape", () => {
  const { source } = run("export function f(a: { x: number }): { x: number } { return { x: a.x + 1 }; }");
  assert.equal(source.match(/structure /g).length, 1, source);
});

test("generic functions keep their type parameters", () => {
  emits("export function f<T>(xs: T[]): T[] { return xs.slice(1); }", "{T : Type}");
  rejects("export function f<T>(a: T, b: T) { return a === b; }", /only supported/);
  // `Option T` is only `T | undefined` when `T` itself can't be `undefined`.
  rejects("export function f<T>(xs: T[]): T | undefined { return xs[0]; }", /`T` could itself be `null` or `undefined`.*T extends \{\}/);
  rejects("export function f<T>(a: T | null): T | null { return a; }", /T extends \{\}/);
  emits("export function f<T extends {}>(xs: T[]): T | undefined { return xs[0]; }", "(xs : (List T)) : Result (Option T)");
  emits("export function f<T extends {}>(a: T | undefined, d: T): T { return a ?? d; }", "(a : (Option T)) (d : T) : Result T");
  // A call names the type arguments, read off the callee's declared and instantiated types.
  emits("function g<T>(a: T): T[] { return [a]; } export function f(x: string) { return g(x); }", "_root_.a.g (T := Js.Str) x");
  emits("interface Box<T> { v: T } function g<T>(b: Box<T>): T { return b.v; } export function f(b: Box<number>) { return g(b); }", "_root_.a.g (T := Js.Num) b");
  emits("function g<T>(a: T): T[] { return [a]; } export function f<U>(x: U) { return g(x); }", "_root_.a.g (T := U) x");
  emits("function g<T>(a: T): T { return a; } export function f(x?: number) { return g(x); }", "(T := (Option Js.Num))");
  emits("function g<T>(): T[] { return []; } export function f() { return g<number>(); }", "(T := Js.Num)");
  rejects("function g<T>(a: number): number { return a; } export function f() { return g<string>(1); }", /can't be read off this call/);
  rejects("export function f<T>(xs: T[], x: T) { return xs.includes(x); }", /could be an object/);
  rejects("export function f<T>(xs: T[] | undefined, x: T) { return xs?.includes(x); }", /compares identity/);
  const nested = run("interface Box<T> { value: T } export function f(b: Box<Box<number>>): number { return b.value.value; }");
  assert.equal(nested.signatures["a.ts::f"].params[0].fields[0].type.fields[0].type.kind, "number");
  emits("export function f<T extends number | string>(xs: T[], x: T) { return xs.includes(x); }", "Js.includes xs x");
  rejects("export function f<T extends number>(xs: T[], x: T) { return xs.indexOf(x, 1); }", /start index/);
  rejects("export function f(xs: number[], x: number) { return xs.includes(x, 1); }", /start index/);
  rejects("interface N<T> { value: T; next: N<T[]> | null } export function f(l: N<number>): number { return l.value; }", /growing type argument/);
  const deep = run("interface B<T> { v: T } export function f(b: B<B<B<B<B<B<B<B<B<B<number>>>>>>>>>>): number { return 1; }");
  assert.ok(JSON.stringify(deep.signatures).length < 20000);
});

test("null checks in their other spellings", () => {
  emits("export function f(a: number | null) { return a ?? 0; }", "| none => do");
  emits("interface A { x: number } export function f(a: A | null) { return a?.x; }", "Option.map (fun item");
  emits("interface A { x?: number } export function f(a: A | null) { return a?.x; }", "Option.bind a");
  emits("interface A { x: number } export function f(a: A | null) { if (a) return a.x; return 0; }", "match a with");
  emits("interface A { x: number } export function f(a: A | null) { if (!a) return 0; return a.x; }", "match a with");
  emits("interface A { x: number } export function f(a: A | null) { if (a !== null && a.x > 0) { return a.x; } return 0; }", "match a with");
  emits("interface A { x: number } export function f(a: A | null) { if (a === null || a.x > 0) { return 1; } return a.x; }", "match a with");
  // Both nullish values are one `none`: loose tests read it exactly, strict ones are refused where used.
  emits("export function f(a: number | null | undefined) { return a == null ? 0 : a; }", "match a with");
  rejects("export function f(a: number | null | undefined) { return a === null ? 0 : 1; }", /can't tell `null` from `undefined`/);
  emits("export function f(a: string | null) { return a ? 1 : 0; }", "Js.truthyStr a = true", "Js.unwrap a");
});

test("a read the project assumes is present stops the model when it isn't", () => {
  emits("interface A { x: number } export function f(xs: A[]) { return xs[0].x; }", "Js.unwrap");
  emits("export function f(xs: number[]) { const a: number = xs[0]; return a; }", "Js.unwrap");
});

test("module-level values are computed once", () => {
  emits("const LIMIT = 2 * 3; export function f(a: number) { return a + LIMIT; }", "def a.LIMIT : Result Js.Num");
  emits("const C = { a: 1 }; export function f(a: number) { return a + C.a; }", "_root_.a.C");
  emits("const NAMES = ['a', 'b']; export function f(a: string) { return NAMES.includes(a); }");
});

test("forEach is a loop, and return only ends one call", () => {
  emits("export function f(xs: number[]) { let s = 0; xs.forEach(x => { s += x; }); return s; }", "Aeneas.Std.loop");
  // an expression-bodied callback is wrapped in a synthetic statement, which has no source position
  emits("export function f(xs: number[]) { let s = 0; xs.forEach(x => (s += x)); return s; }", "Aeneas.Std.loop");
  emits("export function f(xs: number[]) { let s = 0; xs.forEach(x => { s += 1; if (x > 0) return; s += x; }); return s; }", ".cont (tmp2, s_2)");
  rejects("export function f() { const a = [1]; a.forEach(x => { a.push(x); }); return a; }", /looping over/);
});

test("identity comparison isn't approximated", () => {
  rejects("interface L { n: number } export function f(xs: L[], x: L) { return xs.includes(x); }", /identity/);
  rejects("export function f(a: number[], b: number[]) { return a === b; }", /only supported on/);
});

test("truth follows JavaScript, by type", () => {
  emits("export function f(a?: number) { if (a) { return a; } return 0; }", "Js.truthyNum a = true");
  emits("export function f(a?: boolean) { return a ? 1 : 0; }", "Js.truthyBool a = true");
  emits("export function f(a: number[] | null) { return a ? 1 : 0; }", "match a with");
  emits("interface R { s?: string } export function f(r: R) { return r.s ? r.s.length : 0; }", "Js.truthyStr r.s = true");
  rejects("export function f(a: number[]) { if (a) { return 1; } return 0; }", /always truthy/);
  rejects(`type M = "a" | "b"; export function f(a: M) { return a ? 1 : 0; }`, /always truthy/);
  emits("export function f(a: string, b: number) { if (a && b) { return 1; } return 0; }", "(a ≠ []) ∧ (b.val ≠ 0)");
  emits("export function f(a?: string) { if (a && a.length > 1) { return a; } return ''; }", "Js.truthyStr a = true");
  emits("export function f(a: 1 | 2, b: number) { return a === b; }", "a.val = b.val");
});

test("\`&&\` and \`||\` as values keep the value", () => {
  emits("export function f(a: string, b: string) { return a || b; }", "a ≠ []");
  emits("export function f(a: number, b: number) { return a && b; }", "a.val ≠ 0");
  emits("export function f(a?: string) { return a || 'x'; }", "Js.truthyStr a = true");
  emits("interface R { x: number } export function f(a?: R): number | undefined { return a && a.x; }", "Result.ok none");
  emits("export function f(a: string | null, b: boolean): boolean { return a !== null && b; }");
  rejects("declare function g(): string; export function f() { return g() || 'x'; }", /no body|no source|variable or field/);
});

test("null tests work anywhere, and still tell null from undefined", () => {
  emits("export function f(a: number | null) { const b = a === null; return b; }", "Option.isNone a = true");
  emits("export function f(a: number | undefined) { return a !== undefined; }", "¬(Option.isNone a = true)");
  emits("export function f(a: number | null | undefined) { return a == null; }", "Option.isNone a = true");
  emits("export function f(a: number | null | undefined) { return a != null; }", "Option.isNone a = true");
  rejects("export function f(a: number | null | undefined) { return a === null; }", /can't tell `null` from `undefined`/);
  rejects("export function f(a: number | undefined) { const b = (a as unknown) === null; return b; }", /assertion|null check/);
  rejects("export function f(a: number) { return a == 1; }", /operator/);
});

test("equality on optional values", () => {
  emits("export function f(a?: boolean) { return a === true; }", "a = some true");
  emits("export function f(a: string | null, b: string) { return a === b; }", "a = some b");
  emits("export function f(a?: string, b?: string) { return a === b; }", "a = b");
  rejects("export function f(a: string | null, b?: string) { return a === b; }", /only supported/);
  rejects("export function f(a: string | null | undefined, b: string | null | undefined) { return a === b; }", /`===` is only supported/);
  emits(`type M = "a" | "b"; export function f(a: M, b: M) { return a === b; }`, "a = b");
  emits("export function f(a: 'x' | 'y', b: number) { return (a as string) === String(b); }", "a = (Js.numStr b)");
  rejects("export function f(a: string | null, b: number) { return (a as number | null) === b; }", /used as|supported/);
});

test("switch handles grouped cases, default and a final break", () => {
  emits(`type S = "a" | "b" | "c"; export function f(s: S) {
    let r = 0;
    switch (s) { case "a": case "b": r = 1; break; default: r = 2; }
    return r; }`, "| .a =>", "| .c =>");
  rejects(`type S = "a" | "b"; export function f(s: S) { let r = 0; switch (s) { case "a": r = 1; case "b": r = 2; } return r; }`, /falling through|TypeScript error/);
});

test("self-recursion becomes a fixpoint, and mutual recursion one mutual block of them", () => {
  emits("export function f(n: number): number { return n <= 0 ? 0 : f(n - 1); }", "partial_fixpoint", "a.f tmp");
  const mutual = run(`function g(n: number): number { return n <= 0 ? 0 : f(n - 1); }
    function h(n: number): number { return n <= 0 ? 1 : g(n - 1); }
    export function f(n: number): number { return n <= 0 ? 2 : g(n - 1) + h(n - 1); }`);
  assert.deepEqual(mutual.failures, {}, mutual.source);
  assert.match(mutual.source, /mutual\n\n( *-- src:[^\n]*\n|\n)*def a\.g [^]*?partial_fixpoint\n( *-- src:[^\n]*\n|\n)*def a\.h [^]*?partial_fixpoint\n( *-- src:[^\n]*\n|\n)*def a\.f [^]*?partial_fixpoint\n\nend/);
  assert.ok(!mutual.source.includes("_root_.a.g"), mutual.source);
});

test("bigint stays exact and division follows JavaScript", () => {
  emits("export function f(a: bigint, b: bigint) { return (a * 2n + 1n) / b; }", "(a * (2 : Int))", "Js.bdiv");
  emits("export function f(a: bigint) { return a < 3n; }", "a < (3 : Int)");
  emits("export function f(a: number): bigint { return BigInt(a); }", "Result.ok (a.val)");
  emits("export function f(): bigint { return BigInt(10000); }", "Result.ok (10000)");
  rejects("export function f(a: bigint, b: number) { return a + b; }", /TypeScript error/);
  rejects("export function f(a: string): bigint { return BigInt(a); }", /call isn't to a function/);
  rejects("export function f(a: number | undefined): bigint { return BigInt(a); }", /call isn't to a function|TypeScript error/);
  rejects("export function f(a: number): bigint { const x = a + 0.5; return BigInt(a); }", /call isn't to a function/);
  rejects("function g(a: number): bigint { return BigInt(a); } export function f(a: number): bigint { const x = a + 0.5; return g(a); }", /call isn't to a function/);
  rejects("export function f(a: number): bigint { return BigInt(a + 0.5); }", /call isn't to a function/);
  emits("function BigInt(x: number): bigint { return 0n; } export function f(a: number): bigint { return BigInt(a); }", "_root_.a.BigInt a");
  rejects("function BigInt(x: number): bigint { return 0n; } export function f(a: number) { throw new Error(String(BigInt(a))); }", /call inside a thrown/);
});

test("code outside the subset can't reach a function through a closure", () => {
  rejects("export function f(a: number) { const g = (b: number) => a + b; return g(1); }", /not supported|can see/);
  rejects("export function f(a: number) { function g() { return a; } return g(); }", /not supported/);
});

test("a local can't shadow what the generated code refers to", () => {
  rejects("export function f(none: number) { return none; }", /none/);
  rejects("export function f(a: number) { const Js = a; return Js; }", /Js/);
});

test("Math must be the real Math", () => {
  rejects("const Math = 1; export function f(a: number) { return Math.floor(a); }", /TypeScript error/);
  rejects(`import { Math } from "./b.ts"; export function f(a: number) { return Math.floor(a); }`, /see|outside|not supported/,
    { "b.ts": "export const Math = { floor: (a: number) => a + 1 };" });
});

test("a shadow JavaScript file, a compiler switch or a side effect rejects the file", () => {
  const source = "export function f(a: number) { return a; }";
  rejects(source, /beside/, { "a.js": "export const f = () => 0;" });
  rejects(`// @ts-nocheck\n${source}`, /@ts-/);
  rejects(`export function f(a: number) {\n  // @ts-expect-error\n  const x: string = 1;\n  return a;\n}`, /@ts-/);
  rejects(`import "./b.ts";\n${source}`, /side effects/, { "b.ts": "export {};" });
  rejects(`Math.floor = (a: number) => a;\n${source}`, /replaces a built-in/);
  rejects(`function g() { Array.prototype.map = () => []; }\n${source}`, /replaces a built-in/);
  rejects(`Object.defineProperty(Math, "floor", { value: 1 });\n${source}`, /replaces a built-in/);
  rejects(`(globalThis as any).Math = {};\n${source}`, /replaces a built-in/);
});

test("package imports resolve through the protected mapping, not the candidate's", () => {
  const make = (name, helper) => {
    const repo = join(dir, name);
    mkdirSync(join(repo, "packages/core/src"), { recursive: true });
    writeFileSync(join(repo, "packages/core/package.json"), JSON.stringify({ name: "@acme/core" }));
    writeFileSync(join(repo, "packages/core/src/index.ts"), helper);
    return repo;
  };
  const base = make("policy", "export function g(a: number) { return a + 1; }");
  const head = make("head", "export function g(a: number) { return a + 2; }");
  // The candidate adds a package claiming the name, which the base doesn't map.
  mkdirSync(join(head, "fake"), { recursive: true });
  writeFileSync(join(head, "fake/package.json"), JSON.stringify({ name: "@acme/fake" }));
  writeFileSync(join(head, "fake/index.ts"), "export function g(a: number) { return a; }");
  writeFileSync(join(head, "a.ts"), `import { g } from "@acme/core"; export function f(a: number) { return g(a); }`);
  writeFileSync(join(head, "b.ts"), `import { g } from "@acme/fake"; export function f(a: number) { return g(a); }`);
  const good = translate({ root: head, repository: head, policyRoot: base, module: "M", targets: ["a.ts::f"] });
  assert.deepEqual(good.failures, {});
  assert.ok(good.source.includes("Js.lit (2)"), good.source);
  const bad = translate({ root: head, repository: head, policyRoot: base, module: "M", targets: ["b.ts::f"] });
  assert.ok(bad.failures["b.ts::f"]);
});

test("a problem with a file rejects every target in it, not only the first", () => {
  const root = join(dir, `p${count++}`);
  mkdirSync(root);
  writeFileSync(join(root, "a.ts"), "export function f(a: number) { return a; }\nexport function g(a: number) { return a; }\n");
  writeFileSync(join(root, "a.js"), "export const f = () => 0;\n");
  const result = translate({ root, module: "M", targets: ["a.ts::f", "a.ts::g"] });
  assert.match(result.failures["a.ts::f"], /beside/);
  assert.match(result.failures["a.ts::g"], /beside/);
});

test("a problem in a callee's file rejects every caller", () => {
  const root = join(dir, `p${count++}`);
  mkdirSync(root);
  writeFileSync(join(root, "a.ts"), `import { h } from "./b.ts";
    export function f(a: number) { return h(a); }
    export function g(a: number) { return h(a) + 1; }\n`);
  writeFileSync(join(root, "b.ts"), "export function h(a: number) { return a; }\nMath.floor = (x: number) => x;\n");
  const result = translate({ root, module: "M", targets: ["a.ts::f", "a.ts::g"] });
  assert.deepEqual(Object.keys(result.failures).sort(), ["a.ts::f", "a.ts::g"]);
});

test("only what a function reaches matters", () => {
  const f = "export function f(a: number) { return a + 1; }";
  assert.deepEqual(run(`import { x } from "missing-package";\nexport const y = x;\n${f}`).failures, {});
  assert.deepEqual(run(`const broken: string = 1;\nexport const config = { a: "b" };\n${f}`).failures, {});
  assert.deepEqual(run(`let counter = 0;\nexport function g() { counter += 1; }\n${f}`).failures, {});
  assert.deepEqual(run(`// @ts-ignore\nconst broken: string = 1;\n${f}`).failures, {});
  rejects(`import { x } from "missing-package";\nexport function f(a: number) { return x + a; }`, /TypeScript error|`any`/);
  rejects("let n = 0; export function f(a: number) { return a + n; }", /module-level/);
  rejects("const broken: string = 1; const n = 2; export function f(a: number) { return a + g(); }\nfunction g(): number { const b: string = 1; return 1; }", /TypeScript error/);
});

test("a function with no source is rejected", () => {
  rejects("declare function g(a: number): number; export function f(a: number) { return g(a); }", /module-level|no body|no source/);
  rejects(`import { g } from "./b"; export function f(a: number) { return g(a); }`, /outside|no source|error/,
    { "b.d.ts": "export function g(a: number): number;" });
  rejects(`import { g } from "some-package"; export function f(a: number) { return g(a); }`, /TypeScript error|`any`/);
});

test("a failed target stays declared so that the other targets are judged", () => {
  const result = run("export function f(a: number) { return Math.sqrt(a); }");
  assert.ok(result.source.includes("axiom a.f"), result.source);
});

test("calls cross files through their own namespaces", () => {
  const result = run(`import { g } from "./b.ts"; export function f(a: number) { return g(a); }`,
    { "b.ts": "export function g(a: number) { return a + 1; }" });
  assert.deepEqual(result.failures, {});
  assert.ok(result.source.includes("_root_.b.g a"));
});

test("a field named after a Lean token is quoted", () => {
  const { source } = run(`export type P = { name: string; to: number };\nexport function f(p: P): number {\n  return p.to;\n}`);
  assert.match(source, /«name» : Js\.Str/);
});

test("the Node comparison stands in for imports the target doesn't reach", async () => {
  const repo = join(dir, "standins");
  mkdirSync(join(repo, "src/lib"), { recursive: true });
  writeFileSync(join(repo, "src/lib/errors.ts"), `throw new Error("must not load");\nexport class Oops extends Error {}\n`);
  writeFileSync(join(repo, "src/lib/index.ts"), "export const STEP = 2n;\n");
  writeFileSync(join(repo, "src/a.ts"), `import { STEP } from "./lib";
import { Oops } from "./lib/errors";
import { thing } from "some-package";
const made = thing({ a: 1 });
export class Late extends Oops {}
export function unrelated() { return made; }
export function twice(a: bigint): bigint {
  return a * STEP;
}
`);
  const result = translate({ root: repo, module: "M", targets: ["src/a.ts::twice"] });
  assert.deepEqual(result.failures, {});
  const out = join(dir, "standins-out");
  mkdirSync(out);
  await differential({ root: repo, out, module: "M", signatures: result.signatures, files: result.files, imports: result.imports, cases: 3 });
  const replay = readFileSync(join(out, "Differential.lean"), "utf8");
  assert.equal(replay.match(/#eval/g).length, 3);
});

test("the Node comparison covers nullable type arguments and the copy for a wrapped parameter", async () => {
  const repo = join(dir, "nullable-args");
  mkdirSync(repo, { recursive: true });
  writeFileSync(join(repo, "tsconfig.json"), JSON.stringify({ compilerOptions: { strict: true } }));
  writeFileSync(join(repo, "a.ts"), `interface Box<T> { value: T }
interface Slot<T> { v?: T }
export function f(b: Box<number | null>, s: Slot<number>): number {
  if (b.value === null) return s.v === undefined ? 0 : 1;
  return b.value;
}
`);
  const result = translate({ root: repo, module: "M", targets: ["a.ts::f"] });
  assert.deepEqual(result.failures, {}, result.source);
  assert.ok(result.source.includes("(b : (_root_.a.Box (Option Js.Num)))"), result.source);
  assert.match(result.source, /structure a\.Slot \(T : Type\) where\n  v : \(Option T\)/);
  const out = join(dir, "nullable-args-out");
  mkdirSync(out);
  await differential({ root: repo, out, module: "M", signatures: result.signatures, files: result.files, imports: result.imports, cases: 40 });
  const replay = readFileSync(join(out, "Differential.lean"), "utf8");
  assert.equal(replay.match(/#eval/g).length, 40);
  assert.match(replay, /Box\.mk none/);
  assert.match(replay, /Slot\.mk none/);
});

test("the Node comparison covers mutually recursive functions over a recursive union", async () => {
  const repo = join(dir, "mutual-args");
  mkdirSync(repo, { recursive: true });
  writeFileSync(join(repo, "tsconfig.json"), JSON.stringify({ compilerOptions: { strict: true } }));
  writeFileSync(join(repo, "a.ts"), `type J = { kind: "num"; n: number } | { kind: "list"; items: J[] };
export function sum(j: J): number {
  switch (j.kind) { case "num": return j.n; case "list": return items(j.items, 0); }
}
function items(xs: J[], i: number): number { return i >= xs.length ? 0 : sum(xs[i]) + items(xs, i + 1); }
`);
  const result = translate({ root: repo, module: "M", targets: ["a.ts::sum"] });
  assert.deepEqual(result.failures, {}, result.source);
  assert.match(result.source, /\nmutual\n( *-- src:[^\n]*\n|\n)*def a\.items [^]*\n( *-- src:[^\n]*\n|\n)*def a\.sum [^]*\nend\n/);
  const out = join(dir, "mutual-args-out");
  mkdirSync(out);
  await differential({ root: repo, out, module: "M", signatures: result.signatures, files: result.files, imports: result.imports, cases: 30 });
  const replay = readFileSync(join(out, "Differential.lean"), "utf8");
  assert.equal(replay.match(/#eval/g).length, 30);
  assert.match(replay, /\.list \[[^\]]/);
});

test("the Node comparison covers declared types that hold each other", async () => {
  const repo = join(dir, "mutual-types");
  mkdirSync(repo, { recursive: true });
  writeFileSync(join(repo, "tsconfig.json"), JSON.stringify({ compilerOptions: { strict: true } }));
  writeFileSync(join(repo, "a.ts"), `type Doc = { kind: "num"; n: number } | { kind: "obj"; fields: Field[] };
interface Field { key: string; value: Doc }
export function count(d: Doc): number {
  switch (d.kind) { case "num": return d.n; case "obj": return fields(d.fields, 0); }
}
function fields(fs: Field[], i: number): number { return i >= fs.length ? 0 : count(fs[i].value) + fields(fs, i + 1); }
`);
  const result = translate({ root: repo, module: "M", targets: ["a.ts::count"] });
  assert.deepEqual(result.failures, {}, result.source);
  assert.match(result.source, /\nmutual\nstructure a\.Field where[^]*\ninductive a\.Doc where[^]*\nend\n/);
  const out = join(dir, "mutual-types-out");
  mkdirSync(out);
  await differential({ root: repo, out, module: "M", signatures: result.signatures, files: result.files, imports: result.imports, cases: 30 });
  const replay = readFileSync(join(out, "Differential.lean"), "utf8");
  assert.equal(replay.match(/#eval/g).length, 30);
  assert.match(replay, /a\.Field\.mk/);
});

test("overlapping cycles of declared types are one mutual block", () => {
  const result = run(`interface A { b: B | null; n: number }
interface B { a: A | null; c: C | null }
interface C { b: B | null }
export function f(a: A): number { return a.b === null ? 0 : 1; }`);
  assert.deepEqual(result.failures, {}, result.source);
  assert.match(result.source, /mutual\nstructure a\.C where[^]*\nstructure a\.B where[^]*\nstructure a\.A where[^]*\nend\n/);
});

test("each member of an async cycle reports the effects any member calls", () => {
  const root = join(dir, `p${count++}`);
  mkdirSync(root);
  writeFileSync(join(root, "world.ts"), WORLD);
  writeFileSync(join(root, "a.ts"), `import { save, count } from "./world";
async function g(n: number): Promise<number> { return n <= 0 ? 0 : await f(n - 1); }
export async function f(n: number): Promise<number> { const r = await g(n); await save("a", "b"); return r + (await count()); }
`);
  const ok = translate({ root, module: "M", targets: ["a.ts::f", "a.ts::g"], requireTypes: true, effects: EFFECTS });
  assert.deepEqual(ok.failures, {}, ok.source);
  assert.deepEqual(ok.effects["a.ts::g"], ["count", "save"]);
  assert.deepEqual(ok.effects["a.ts::f"], ["count", "save"]);
});

test("the Node comparison builds values of records that hold each other", async () => {
  const repo = join(dir, "mutual-records");
  mkdirSync(repo, { recursive: true });
  writeFileSync(join(repo, "tsconfig.json"), JSON.stringify({ compilerOptions: { strict: true } }));
  writeFileSync(join(repo, "a.ts"), `interface A { kids: B[]; n: number }
interface B { a: A }
export function f(a: A): number { return a.kids.length + a.n; }
`);
  const result = translate({ root: repo, module: "M", targets: ["a.ts::f"] });
  assert.deepEqual(result.failures, {}, result.source);
  const out = join(dir, "mutual-records-out");
  mkdirSync(out);
  await differential({ root: repo, out, module: "M", signatures: result.signatures, files: result.files, imports: result.imports, cases: 40 });
  assert.equal(readFileSync(join(out, "Differential.lean"), "utf8").match(/#eval/g).length, 40);
});

test("?. reads a length, and refuses other built-in members", () => {
  emits("export function f(a?: number[]) { return a?.length ?? 0; }", "Js.len item");
  rejects("export function f(a?: Map<string, number>) { return a?.size ?? 0; }", /only supported on fields/);
});

test("a literal compares with an optional value through some", () => {
  emits(`export type K = "x" | "y";\nexport function f(a?: K) {\n  if (a === "x") return 1;\n  if (a === "y") return 2;\n  return 3;\n}`,
    "a = some .x", "a = some .y");
  emits(`export function f(a?: string) { return a === "x"; }`, "a = some (js!");
});

test("number built-ins", () => {
  emits("export function f(a: number) { return Number.isFinite(a); }", "Js.Dbl.isFinite a");
  emits("export function f(a?: number) { return Number.isInteger(a); }", "map Js.Dbl.isInteger", ".getD false");
  emits("export function f(a: number) { return Number.isNaN(a); }", "Js.Dbl.isNaN a");
  emits("export function f(a: number) { return Number.isSafeInteger(a); }", "Js.Dbl.isSafe a");
  emits("export function f(a: number) { return a.toFixed(2); }", "Js.toFixed a");
  emits("export function f(a: number) { return a.toFixed(); }", "Js.numStr a");
  emits("export function f(a: number) { return a.toString(); }", "Js.numStr a");
  emits("export function f(a: boolean) { return a.toString(); }", "Js.boolStr a");
  emits("export function f(a: string) { return parseInt(a); }", "Js.parseIntStr true a");
  emits("export function f(a: string) { return Number.parseInt(a, 10); }", "Js.parseIntStr false a");
  emits("export function f(a: string) { return Boolean(a); }", "decide");
  rejects("export function f(a: string) { return parseInt(a, 16); }", /see|no source/);
  rejects("export function f(a: number) { return a.toString(2); }", /see|no source/);
  rejects("export function f(a: unknown) { return Number.isFinite(a); }", /unknown/);
  // A name the code declares itself is not the built-in.
  rejects("function isNaN(a: number) { return a > 1; }\nexport function f(a: string) { return isNaN(1) ? a : parseInt; }", /./);
});

test("an outside call is only usable as the policy lists it", () => {
  const call = (source, assumes) => {
    const root = join(dir, `p${count++}`);
    mkdirSync(root);
    writeFileSync(join(root, "a.ts"), source);
    mkdirSync(join(root, "node_modules/slugger"), { recursive: true });
    writeFileSync(join(root, "node_modules/slugger/package.json"), '{"name":"slugger","types":"index.d.ts"}');
    writeFileSync(join(root, "node_modules/slugger/index.d.ts"), `
      export function slug(a: string): string;
      export function find(a: string, b?: number): string | undefined;
      export function now(): number;
      export function send(a: string): void;
      export function id<T>(a: T): T;
      export function all(...a: string[]): string;
      export function later(a: string): Promise<string>;`);
    return translate({ root, module: "M", targets: ["a.ts::f"], assumes });
  };
  const using = (fn, args = '"x"') => `import { ${fn} } from "slugger";\nexport function f(): unknown { return ${fn}(${args}); }`.replace("unknown", fn === "find" ? "string | undefined" : "string");
  const slug = { call: "slugger::slug", signature: "(a: string): string" };
  assert.match(call(using("slug"), []).failures["a.ts::f"], /no source|can see/);
  const ok = call(using("slug"), [slug]);
  assert.deepEqual(ok.failures, {});
  assert.ok(ok.source.includes("opaque Proofci.Assumed.slugger.slug : Js.Str → Result Js.Str"), ok.source);
  assert.deepEqual(ok.assumed["a.ts::f"], ["slugger::slug"]);
  assert.match(call(using("slug"), [{ ...slug, signature: "(a: string): number" }]).failures["a.ts::f"], /but `assumes` lists/);
  const find = call(using("find"), [{ call: "slugger::find", signature: "(a: string, b?: number | undefined): string | undefined" }]);
  assert.deepEqual(find.failures, {});
  assert.ok(find.source.includes("(js!\"x\") none"), find.source);
  const refused = (fn, signature, args, pattern) => assert.match(call(using(fn, args), [{ call: `slugger::${fn}`, signature }]).failures["a.ts::f"], pattern);
  refused("id", "(a: string): string", '"x"', /signature `<T>\(a: T\): T`/);
  const id = call(using("id"), [{ call: "slugger::id", signature: "<T>(a: T): T" }]);
  assert.deepEqual(id.failures, {});
  assert.ok(id.source.includes("opaque Proofci.Assumed.slugger.id {T : Type} : T → Result T"), id.source);
  assert.ok(id.source.includes("_root_.Proofci.Assumed.slugger.id (T := Js.Str) (js!\"x\")"), id.source);
  refused("all", "(...a: string[]): string", '"x"', /rest parameter/);
  assert.match(call(`import { now } from "slugger";\nexport function f(): number { return now(); }`, [{ call: "slugger::now", signature: "(): number" }]).failures["a.ts::f"], /no arguments/);
  refused("later", "(a: string): Promise<string>", '"x"', /Promise/);
  // A caller inherits what its callee relies on.
  const nested = call(`import { slug } from "slugger";\nfunction g(a: string): string { return slug(a); }\nexport function f(): string { return g("x") + g("y"); }`, [slug]);
  assert.deepEqual(nested.assumed["a.ts::f"], ["slugger::slug"]);
});

test("each member of a mutual cycle relies on what any member calls, and keeps its string literals", () => {
  const root = join(dir, `p${count++}`);
  mkdirSync(root);
  writeFileSync(join(root, "a.ts"), `import { slug } from "not-installed";
function g(a: string, n: number): string { return n <= 0 ? "_root_.a.g" : f(a, n - 1); }
export function f(a: string, n: number): string { const b = g(a, n); return slug(b); }
`);
  const ok = translate({ root, module: "M", targets: ["a.ts::f", "a.ts::g"], assumes: [{ call: "not-installed::slug", signature: "(a: string): string" }] });
  assert.deepEqual(ok.failures, {}, ok.source);
  assert.deepEqual(ok.assumed["a.ts::f"], ["not-installed::slug"]);
  assert.deepEqual(ok.assumed["a.ts::g"], ["not-installed::slug"]);
  assert.ok(ok.source.includes('js!"_root_.a.g"'), ok.source);
});

test("a listed call whose package isn't installed takes its types from the policy", () => {
  const root = join(dir, `p${count++}`);
  mkdirSync(root);
  writeFileSync(join(root, "a.ts"), `import { slug } from "not-installed";\nexport function f(a: string): string { return slug(a); }`);
  const target = ["a.ts::f"];
  const signature = "(a: string): string";
  assert.ok(translate({ root, module: "M", targets: target }).failures["a.ts::f"]);
  const ok = translate({ root, module: "M", targets: target, assumes: [{ call: "not-installed::slug", signature }] });
  assert.deepEqual(ok.failures, {});
  assert.ok(ok.source.includes("Proofci.Assumed.not_installed.slug"), ok.source);
  // Listing a different function doesn't make this one usable.
  assert.ok(translate({ root, module: "M", targets: target, assumes: [{ call: "not-installed::other", signature }] }).failures["a.ts::f"]);
});

test("the action requires every function a guarantee reaches to write its types", () => {
  const typed = (source, extra) => {
    const root = join(dir, `p${count++}`);
    mkdirSync(root);
    writeFileSync(join(root, "a.ts"), source);
    for (const [path, text] of Object.entries(extra ?? {})) writeFileSync(join(root, path), text);
    return translate({ root, module: "M", targets: ["a.ts::f"], requireTypes: true }).failures["a.ts::f"];
  };
  assert.match(typed("export function f(a: number) { return a + 1; }"), /add a return type of `number`/);
  assert.match(typed("export function f(a) { return 1; }"), /TypeScript error|`a: any`/);
  assert.match(typed("function g(a: number) { return a; }\nexport function f(a: number): number { return g(a); }"), /add a return type of `number`/);
  assert.equal(typed("export function f(a: number): number { return [a].map(x => x + 1).length; }"), undefined);
  assert.equal(typed("export const f = (a: number): number => a + 1;"), undefined);
  assert.equal(typed("type F = (a: number) => number;\nexport const f: F = a => a + 1;"), undefined);
});

test("a set is built from an array and read by value", () => {
  emits(`export function f(a: string[], k: string) { return new Set(a).has(k); }`, "Js.setHas (Js.setOf a) k");
  emits(`export function f(a: number[]) { return new Set(a).size; }`, "Js.setOf a");
  emits(`export function f(a: string[]) { return [...new Set(a)]; }`, "Js.setOf a");
  emits(`export type K = "x" | "y";\nexport function f(a: K[], k: K) { return new Set(a).has(k); }`, "Js.setOf a");
  rejects(`export function f(a: string) { return new Set(a).size; }`, /on an array/);
  rejects(`export function f(a: string[]) { return new Map(a.map(x => [x, 1])).size; }`, /new Map/);
  rejects(`export type R = { x: number };\nexport function f(a: R[]) { return new Set(a).size; }`, /can be keys/);
});

test("a template prints optional values, enums and unions of literals", () => {
  const kind = `export type K = "x" | "y";\n`;
  emits("export function f(a?: string) { return `<${a}>`; }", "Js.showUndef id a");
  emits("export function f(a: string | null) { return `<${a}>`; }", "Js.showNull id a");
  emits("export function f(a?: number) { return `<${a}>`; }", "Js.showUndef Js.numStr a");
  emits("export function f(a?: boolean) { return `<${a}>`; }", "Js.showUndef Js.boolStr a");
  emits(`${kind}export function f(a: K) { return \`<\${a}>\`; }`, ".toJsStr a");
  emits(`${kind}export function f(a?: K) { return \`<\${a}>\`; }`, "Js.showUndef", ".toJsStr a");
  emits(`${kind}export function f(a: K) { return a === "x" ? \`\${a}\` : "n"; }`, ".toJsStr a");
  emits("export function f(n: number) { return `${n === 1 ? '' : 's'}`; }", "if n.val = 1");
  rejects("export function f(a: string | null | undefined) { return `<${a}>`; }", /can't go in a template/);
  rejects("export function f(a: { x: number }) { return `<${a}>`; }", /can go in a template/);
});

test("string search from the end and character codes", () => {
  emits(`export function f(s: string) { return s.lastIndexOf("/"); }`, "Js.strLastIndexOf s");
  emits(`export function f(s: string, i: number) { return s.charCodeAt(i); }`, "Js.charCodeAt s i");
  rejects(`export function f(s: string) { return s.lastIndexOf("/", 2); }`, /with these arguments/);
});

test("a comparison keeps the enumeration after an earlier test narrows it", () => {
  const kind = `export type K = "x" | "y" | "z";\n`;
  emits(`${kind}export function f(a: K) { return a === "x" || a === "y"; }`, "a = .x", "a = .y");
  emits(`${kind}export function f(a: K) {\n  if (a === "x") return 1;\n  if (a === "y") return 2;\n  return a === "z" ? 3 : 4;\n}`, "a = .z");
  emits(`${kind}export type R = { s: K };\nexport function f(r: R) {\n  if (r.s === "x") return 1;\n  return r.s === "y" ? 2 : 3;\n}`, "r.s = .x", "r.s = .y");
  emits(`${kind}export type B<T> = { s: T };\nexport function f(r: B<K>) { return r.s === "x" || r.s === "y"; }`, "r.s = .x", "r.s = .y");
  emits(`export function f(a: string) { return a === "x" || a === "y"; }`, "a = (js!");
  emits(`${kind}export function f(a?: K) { return a === "x" || a === "y"; }`, "a = some .x", "a = some .y");
});

test("a filter with a type guard gives plain values", () => {
  const { source } = run(`export function f(xs: (string | undefined)[]): string[] { return xs.filter((x): x is string => x !== undefined); }\n`);
  assert.match(source, /Js\.unwrapAll tmp/);
});

test("a filter without a type guard keeps the missing values", () => {
  const { source } = run(`export function f(xs: (string | undefined)[]): (string | undefined)[] { return xs.filter(x => x !== "a"); }\n`);
  assert.doesNotMatch(source, /Js\.unwrapAll/);
});

test("a field narrowed inside && is read only when the test passed", () => {
  const { source } = run(`
interface O { on: boolean; wave: number | null }
export function f(w: number, o: O): boolean { return o.on && o.wave !== null && w <= o.wave; }
`);
  const unwrap = source.indexOf("Js.unwrap o.wave"), test = source.indexOf("if (o.on = true)");
  assert.ok(test >= 0 && test < unwrap, source);
});

test("a type parameter with a bound is read at its bound", () => {
  const { source, signatures } = run(`export function f<T extends { to: string }>(xs: T[]): T[] { return xs.filter(x => x.to !== "a"); }\n`);
  assert.doesNotMatch(source, /\{T : Type\}/);
  assert.match(source, /x\.«?to»?/);
  assert.equal(signatures["a.ts::f"].result.item.kind, "record");
});

test("a type parameter with no usable bound stays generic", () => {
  for (const bound of ["", " extends object", " extends unknown[]", " extends () => void"]) {
    const { source } = run(`export function f<T${bound}>(xs: T[]): number { return xs.length; }\n`);
    assert.match(source, /\{T : Type\}/, bound);
  }
});

test("records used only inside a constant are listed for the bridge", () => {
  const { records } = run(`
const ROLES = [{ value: "a" }, { value: "b" }];
const NAMES = ROLES.map(r => r.value);
export function f(r: string): boolean { return NAMES.includes(r); }
`);
  assert.ok(records.some(t => t.kind === "record" && t.fields[0].name === "value"));
});

test("switch on a string, number or field runs its tests in order", () => {
  emits(`export function f(x: string) { switch (x) { case "a": return 1; default: return 0; } }`, 'if (x = (js!"a")) then');
  emits(`export function f(n: number) { switch (n) { case 2: return 1; default: return 0; } }`, "if (n.val =");
  emits(`export function f(o: { m: string }) { switch (o.m) { case "a": { return 1; } default: return 0; } }`, 'if (o.m = (js!"a")) then');
  rejects(`export function f(x: string) { switch (x) { case "a": x = "b"; case "c": return 1; default: return 0; } }`, /Fallthrough case/);
  rejects(`export function f(x: string) { switch (x) { default: return 0; case "a": return 1; } }`, /last case/);
  rejects(`export function f(x: string) { switch (x.trim()) { case "a": return 1; default: return 0; } }`, /this expression/);
});

test("a variable declared without a value is assigned on every path before it is read", () => {
  // date-fns `normalizeTwoDigitYear`
  const { source } = run(`
export function f(twoDigitYear: number, currentYear: number): number {
  const isCommonEra = currentYear > 0;
  const absCurrentYear = isCommonEra ? currentYear : 1 - currentYear;
  let result;
  if (isCommonEra) {
    const rangeEnd = absCurrentYear + 50;
    const isPreviousCentury = twoDigitYear > rangeEnd % 100;
    result = twoDigitYear + rangeEnd - (isPreviousCentury ? 100 : 0);
  } else {
    const rangeStart = absCurrentYear - 50;
    const isPreviousCentury = twoDigitYear >= rangeStart % 100;
    result = twoDigitYear + rangeStart + (isPreviousCentury ? 100 : 0);
  }
  return isCommonEra ? result : 1 - result;
}`);
  assert.match(source, /let result ← Result\.ok \(none : Option Js\.Num\)/);
  assert.match(source, /let result_3 ← if isCommonEra = true then/);
  assert.match(source, /Result\.ok result_3/);
  emits(`export function f(n: number): string { let s: string; if (n > 9) { s = "big"; } else { s = "small"; } return s; }`,
    "(none : Option Js.Str)");
  emits(`export function f(n: number): number { let x; x = n + 1; x = x * 2; return x; }`, "Js.mul x_1");
  emits(`export function f(n: number): number { let x; if (n > 5) { return 0; } x = n; return x; }`);
});

test("a variable declared without a value stops where it might be read unassigned", () => {
  rejects(`export function f(n: number): number { let x; if (n > 0) { x = 1; } return n; }`, /`x` is not assigned on every path/);
  rejects(`export function f(n: number): number { let x; if (n > 0) { x = 1; } return x; }`, /`x` is not assigned on every path|may be read before it is assigned|TypeScript error/);
  rejects(`export function f(n: number): number { let x; return x + n; }`, /never assigned|may be read|TypeScript error/);
  rejects(`export function f(n: number): number { let x; x += n; x = n; return x; }`, /may be read before it is assigned|not assigned on every path|TypeScript error/);
  rejects(`export function f(n: number): number { let x; for (let i = 0; i < n; i++) { x = i; } return n; }`, /not assigned on every path/);
  rejects(`export function f(n: number): string { let x; if (n > 0) { x = 1; } else { x = "a"; } return String(x); }`, /different types|may be read/);
  rejects(`export function f(n: number): number | null { let x: number | null; x = n; return x; }`, /can't hold `null`/);
});

test("|| and && take any left side, which runs once", () => {
  // date-fns `validateDate` in parseISO
  const { source } = run(`
const DAYS_IN_MONTH = [31, null, 31, 30, 31, 30, 31, 31, 30, 31, 30, 31];
function isLeapYearIndex(year: number): boolean { return year % 400 === 0 || (year % 4 === 0 && year % 100 !== 0); }
export function f(year: number, month: number, date: number): boolean {
  return month >= 0 && month <= 11 && date >= 1 && date <= (DAYS_IN_MONTH[month] || (isLeapYearIndex(year) ? 29 : 28));
}`);
  assert.match(source, /\(Js\.at_ tmp\d+ month\)\.join/);
  assert.match(source, /if Js\.truthyNum tmp\d+ = true then/);
  assert.match(source, /Js\.unwrap tmp\d+/);
  emits(`export function f(a: number, b: number): number { return Math.max(a, b) || 7; }`, "Js.max a b", "≠ 0");
  emits(`export function f(a: string): string { return a.trim() && a.slice(1); }`, "Js.trim a", "≠ []");
  emits(`export function f(xs: number[], i: number): number { return xs[i] || 1; }`, "Js.at_ xs i");
  emits(`export function f(a: number, b: number, c: number): number { return (a > b ? a : b) || c; }`);
  emits(`export function f(xs: (number | null)[], i: number): number { return xs[i] || 1; }`, ".join");
  rejects(`export function f(xs: (number | null)[], i: number): number | null { return xs[i] && 1; }`, /`&&` on a value that may be/);
});

test("null and undefined sit in an array whose elements allow them", () => {
  emits(`export function f(a: number): (number | null)[] { return [a, null, 3]; }`, "some a", "none");
  emits(`export function f(a: number): (number | undefined)[] { return [undefined, a]; }`, "none", "some a");
  emits(`export function f(a: string): (string | null)[] { return [null, a, null]; }`, "[none, (some a), none]");
  emits(`export function f(a: number): ((number | null)[] | null)[] { return [[a, null], null]; }`);
  emits(`const SLOTS = [31, null, 30];\nexport function f(): number { let n = 0; for (const s of SLOTS) { if (s !== null) n += s; } return n; }`, "(List (Option Js.Num))");
  rejects(`export function f(a: number): number[] { return [a, null]; }`, /null|assignable|type/);
});

test("an index signature leaves the named fields, and a read through it stops", () => {
  const types = `interface Point { type: "Point"; coordinates: number[]; [foreign: string]: unknown }
interface Bag { count: number; [key: string]: number }\n`;
  const { source } = run(`${types}export function f(p: Point): number { return p.coordinates.length; }`);
  assert.match(source, /structure a\.Point where/);
  assert.doesNotMatch(source, /foreign/);
  emits(`${types}export function f(b: Bag): number { return b.count + 1; }`, "b.count");
  emits(`interface Feature { type: "Feature"; id: number; [foreign: string]: unknown }\nexport function f(n: number): Feature { return { type: "Feature", id: n }; }`);
  rejects(`${types}export function f(b: Bag): number { return b.other; }`, /read through an index signature/);
  rejects(`${types}export function f(b: Bag, k: string): number { return b[k]; }`, /only supported on arrays/);
  rejects(`${types}export function f(b: Bag): Bag { return { ...b, count: 1 }; }`, /spreading a value with an index signature/);
  rejects(`${types}export function f(b: Bag): number { return Object.keys(b).length; }`, /Object|not supported|unsupported|call/);
});

test("an unsupported signature type refuses only its own target", () => {
  const files = [
    ["src/good.ts", "export function good(x: number): number { return x + 1; }\n"],
    ["src/bad.ts", "export function bad(x: symbol): number { return 1; }\n"],
  ];
  const forward = runBatch(files, ["src/good.ts::good", "src/bad.ts::bad"]);
  assert.equal(forward.fatal, null);
  assert.deepEqual(Object.keys(forward.failures), ["src/bad.ts::bad"]);
  assert.match(forward.failures["src/bad.ts::bad"], /type `symbol` is not supported/);
  assert.equal(forward.names["src/good.ts::good"], "src.good.good");
  assert.equal(forward.names["src/bad.ts::bad"], "src.bad.bad");
  assert.match(forward.source, /def src\.good\.good \(x : Js\.Num\) : Result Js\.Num/);
  assert.match(forward.source, /axiom src\.bad\.bad \(x : Js\.Handle\) : Result Js\.Num/);

  const reverse = runBatch(files, ["src/bad.ts::bad", "src/good.ts::good"]);
  assert.equal(reverse.fatal, null);
  assert.deepEqual(reverse.failures, forward.failures);
  assert.equal(reverse.names["src/good.ts::good"], forward.names["src/good.ts::good"]);
  assert.equal(reverse.names["src/bad.ts::bad"], forward.names["src/bad.ts::bad"]);
});

test("protected contracts never see erased parameters or results from failed targets", () => {
  for (const bad of [
    "export function bad(amount): number { return amount; }",
    "export function bad(amount: number): any { return amount; }",
  ]) {
    const files = [["a.ts", bad + " export function good(x: number): number { return x; }"]];
    const targets = ["a.ts::bad", "a.ts::good"];
    const result = runBatch(files, targets, { contractStubs: true });
    assert.match(result.fatal, /the type `any`/);
    assert.doesNotMatch(result.source, /Js\.Handle/);
    assert.deepEqual(Object.keys(result.failures), ["a.ts::bad"]);
    assert.equal(runBatch(files, targets).fatal, null);
  }
});

test("a failed target with a writable signature keeps that exact stub type", () => {
  const result = runBatch([
    ["src/good.ts", "export function good(x: number): number { return x + 1; }\n"],
    ["src/bad.ts", "export function bad(x: number): number { return eval(\"1\"); }\n"],
  ], ["src/good.ts::good", "src/bad.ts::bad"]);
  assert.equal(result.fatal, null);
  assert.deepEqual(Object.keys(result.failures), ["src/bad.ts::bad"]);
  assert.match(result.failures["src/bad.ts::bad"], /eval|no source in the package/);
  assert.match(result.source, /axiom src\.bad\.bad \(x : Js\.Num\) : Result Js\.Num/);
  assert.doesNotMatch(result.source, /Js\.Handle|ProofciAsync/);
});

test("an unsupported generic argument erases the stub type without caching a weakened outer type", () => {
  const result = runBatch([
    ["src/calls.ts", "export type Abi = readonly [{ readonly type: \"event\"; readonly payload: unknown }]\n"
      + "export interface Call<TAbi> { address: string; abi: TAbi; functionName: string }\n"
      + "export function bad(token: string): Call<Abi> {\n"
      + "  return { address: token, abi: [{ type: \"event\", payload: null }] as const, functionName: \"x\" };\n"
      + "}\n"],
    ["src/good.ts", "export function good(x: number): number { return x + 1; }\n"],
  ], ["src/good.ts::good", "src/calls.ts::bad"]);
  assert.equal(result.fatal, null);
  assert.deepEqual(Object.keys(result.failures), ["src/calls.ts::bad"]);
  assert.match(result.source, /axiom src\.calls\.bad \(token : Js\.Str\) : Result Js\.Handle/);
  assert.doesNotMatch(result.source, /structure src\.calls\.Call/);
  assert.match(result.source, /def src\.good\.good/);
});

test("an unsupported shared dependency is not trusted, and a supported one is not poisoned", () => {
  const result = runBatch([
    ["src/dep.ts", "export function unsupportedDep(x: number): number { return eval(\"1\"); }\n"
      + "export function supportedDep(x: number): number { return x + 1; }\n"],
    ["src/use.ts", "import { supportedDep, unsupportedDep } from \"./dep\";\n"
      + "export function usesUnsupported(x: number): number { return unsupportedDep(x); }\n"
      + "export function usesSupported(x: number): number { return supportedDep(x); }\n"],
  ], ["src/use.ts::usesUnsupported", "src/use.ts::usesSupported"]);
  assert.equal(result.fatal, null);
  assert.deepEqual(Object.keys(result.failures), ["src/use.ts::usesUnsupported"]);
  assert.match(result.failures["src/use.ts::usesUnsupported"], /src\/dep\.ts:1:.*no source in the package/);
  assert.equal(result.names["src/use.ts::usesSupported"], "src.use.usesSupported");
  assert.match(result.source, /def src\.dep\.supportedDep/);
  assert.match(result.source, /def src\.use\.usesSupported/);
});

test("a failed async target does not make a later synchronous target trust opaque handles", () => {
  const files = [[
    "src/a.ts",
    "export class Foo { x: number }\n"
      + "export async function bad(x: number): Promise<number> { return eval(\"1\"); }\n"
      + "export function good(f: Foo): Foo { return f; }\n",
  ]];
  const solo = runBatch(files, ["src/a.ts::good"]);
  assert.match(solo.failures["src/a.ts::good"], /classes have no translation yet outside `async` code/);

  for (const targets of [["src/a.ts::bad", "src/a.ts::good"], ["src/a.ts::good", "src/a.ts::bad"]]) {
    const result = runBatch(files, targets);
    assert.equal(result.fatal, null);
    assert.deepEqual(Object.keys(result.failures).sort(), ["src/a.ts::bad", "src/a.ts::good"]);
    assert.equal(result.failures["src/a.ts::good"], solo.failures["src/a.ts::good"]);
    assert.doesNotMatch(result.source, /def src\.a\.good/);
  }
});

test("an erased stub type is not cached or trusted when a later target names the same type", () => {
  const result = runBatch([
    ["src/types.ts", "export type Bag = { n: number; x: symbol }\n"],
    ["src/bad.ts", "import { Bag } from \"./types\";\nexport function bad(b: Bag): number { return 1; }\n"],
    ["src/use.ts", "import { Bag } from \"./types\";\nexport function use(b: Bag): number { return b.n + 1; }\n"],
  ], ["src/bad.ts::bad", "src/use.ts::use"]);
  assert.equal(result.fatal, null);
  assert.deepEqual(Object.keys(result.failures), ["src/bad.ts::bad", "src/use.ts::use"]);
  assert.match(result.failures["src/use.ts::use"], /src\/types\.ts:1: the type `symbol` is not supported/);
  assert.doesNotMatch(result.source, /structure src\.types\.Bag/);
  assert.match(result.source, /axiom src\.bad\.bad \(b : Js\.Handle\)/);
  assert.match(result.source, /axiom src\.use\.use/);
  assert.doesNotMatch(result.source, /def src\.use\.use/);
});

test("an erased stub type cannot make an assumed dependency's unsupported result trusted", () => {
  const result = runBatch([
    ["node_modules/bagger/package.json", "{\"name\":\"bagger\",\"types\":\"index.d.ts\"}"],
    ["node_modules/bagger/index.d.ts", "export interface Bag { n: number; x: symbol }\nexport function makeBag(n: number): Bag;\n"],
    ["src/bad.ts", "import type { Bag } from \"bagger\";\nexport function bad(b: Bag): number { return 1; }\n"],
    ["src/good.ts", "import { makeBag } from \"bagger\";\nexport function good(x: number): number { return makeBag(x).n + 1; }\n"],
  ], ["src/bad.ts::bad", "src/good.ts::good"], {
    assumes: [{ call: "bagger::makeBag", signature: "(n: number): Bag" }],
  });
  assert.equal(result.fatal, null);
  assert.deepEqual(Object.keys(result.failures), ["src/bad.ts::bad", "src/good.ts::good"]);
  assert.match(result.failures["src/good.ts::good"], /node_modules\/bagger\/index\.d\.ts:1: the type `symbol` is not supported/);
  assert.doesNotMatch(result.source, /structure Proofci\.Package\.bagger\.index\.Bag/);
  assert.doesNotMatch(result.source, /def src\.good\.good|Proofci\.Assumed\.bagger\.makeBag/);
});


test("an erased stub type does not cache async-only weakening for synchronous targets", () => {
  const cases = [
    ["a handle field", "export type Bag = { n: number; c: Foo }\nexport class Foo { x: number }\n"],
    ["an empty record", "export type Bag = {}\n"],
    ["recursion through an inline object", "export type Bag = { n: number; inner: { next: Bag | null } }\n"],
  ];
  for (const [label, types] of cases) {
    const files = [["src/a.ts", types
      + "export function bad(b: Bag): number { return 1; }\n"
      + "export function use(b: Bag): number { return 1; }\n"]];
    const solo = runBatch(files, ["src/a.ts::use"]);
    assert.match(solo.failures["src/a.ts::use"], /not supported/, label);

    const targets = ["src/a.ts::bad", "src/a.ts::use"];
    const contract = runBatch(files, targets, { contractStubs: true });
    assert.ok(contract.fatal, label);
    assert.equal(contract.failures["src/a.ts::use"], solo.failures["src/a.ts::use"], label);
    const result = runBatch(files, targets);
    assert.equal(result.fatal, null, label);
    assert.equal(result.failures["src/a.ts::use"], solo.failures["src/a.ts::use"], label);
    assert.equal(result.failures["src/a.ts::bad"], solo.failures["src/a.ts::use"], label);
    assert.doesNotMatch(result.source, /structure src\.a\.Bag/, label);
    assert.doesNotMatch(result.source, /def src\.a\.use/, label);
  }
});

test("targets sharing an unsupported dependency each refuse it, while targets sharing a supported one survive", () => {
  const result = runBatch([
    ["src/dep.ts", "export function badDep(x: number): number { return eval(\"1\"); }\n"
      + "export function goodDep(x: number): number { return x + 1; }\n"],
    ["src/use.ts", "import { badDep, goodDep } from \"./dep\";\n"
      + "export function badUserA(x: number): number { return badDep(x); }\n"
      + "export function badUserB(x: number): number { return badDep(x) + 1; }\n"
      + "export function goodUserA(x: number): number { return goodDep(x); }\n"
      + "export function goodUserB(x: number): number { return goodDep(x) + 1; }\n"],
  ], ["src/use.ts::badUserA", "src/use.ts::badUserB", "src/use.ts::goodUserA", "src/use.ts::goodUserB"]);
  assert.equal(result.fatal, null);
  assert.deepEqual(Object.keys(result.failures), ["src/use.ts::badUserA", "src/use.ts::badUserB"]);
  assert.match(result.failures["src/use.ts::badUserA"], /src\/dep\.ts:1:.*no source in the package/);
  assert.match(result.failures["src/use.ts::badUserB"], /src\/dep\.ts:1:.*no source in the package/);
  assert.equal((result.source.match(/def src\.dep\.goodDep/g) ?? []).length, 1);
  assert.doesNotMatch(result.source, /def src\.dep\.badDep/);
  assert.match(result.source, /def src\.use\.goodUserA/);
  assert.match(result.source, /def src\.use\.goodUserB/);
  assert.match(result.source, /axiom src\.use\.badUserA/);
  assert.match(result.source, /axiom src\.use\.badUserB/);
});

test("an erased stub type rolls back the partial shapes its exact translation emitted", () => {
  const result = runBatch([
    ["src/bad.ts", "type Bad = { kind: \"a\"; okay: { n: number } } | { other: number }\n"
      + "export function bad(x: Bad): number { return 1; }\n"],
    ["src/good.ts", "export function good(x: number): number { return x + 1; }\n"],
  ], ["src/bad.ts::bad", "src/good.ts::good"]);
  assert.equal(result.fatal, null);
  assert.deepEqual(Object.keys(result.failures), ["src/bad.ts::bad"]);
  assert.match(result.failures["src/bad.ts::bad"], /union members need a string `kind` field/);
  assert.match(result.source, /axiom src\.bad\.bad \(x : Js\.Handle\) : Result Js\.Num/);
  assert.doesNotMatch(result.source, /structure Proofci\.Inline|inductive src\.bad\.Bad|structure src\.bad\.Bad/);
  assert.match(result.source, /def src\.good\.good/);
});

test("a package-level target error is still global instead of per-target isolation", () => {
  const root = join(dir, `p${count++}`);
  mkdirSync(root);
  writeFileSync(join(root, "good.ts"), "export function good(x: number): number { return x + 1; }\n");
  assert.throws(
    () => translate({ root, module: "M", targets: ["missing.ts::bad", "good.ts::good"], requireTypes: true }),
    /missing\.ts does not exist/);
});

// ---------------------------------------------------------------------------------------- async

const WORLD = `export interface Link { id: string; userId: string | null }
export async function getLink(id: string): Promise<Link | null> { throw new Error("outside"); }
export async function save(id: string, name: string): Promise<void> { throw new Error("outside"); }
export async function count(): Promise<number> { throw new Error("outside"); }\n`;
const EFFECTS = [
  { id: "getLink", call: "world.ts::getLink", signature: "(id: string): Promise<Link | null>", kind: "read" },
  { id: "save", call: "world.ts::save", signature: "(id: string, name: string): Promise<void>", kind: "write" },
  { id: "count", call: "world.ts::count", signature: "(): Promise<number>", kind: "read" },
];

function runAsync(body, { effects = EFFECTS, world = WORLD, target = "f", files = {} } = {}) {
  const root = join(dir, `p${count++}`);
  mkdirSync(root);
  for (const [path, text] of Object.entries(files)) writeFileSync(join(root, path), text);
  writeFileSync(join(root, "world.ts"), world);
  writeFileSync(join(root, "a.ts"), `import { getLink, save, count } from "./world";\nimport type { Link } from "./world";\n${body}\n`);
  return translate({ root, module: "M", targets: [`a.ts::${target}`], requireTypes: true, effects });
}

function asyncEmits(body, ...fragments) {
  const result = runAsync(body);
  assert.deepEqual(result.failures, {}, body);
  assert.equal(result.fatal, null);
  for (const fragment of fragments) assert.ok(result.source.includes(fragment), `${fragment}\nin\n${result.source}`);
  return result;
}

function asyncRejects(body, pattern, options) {
  const result = runAsync(body, options);
  const reason = result.failures["a.ts::f"] ?? result.fatal;
  assert.ok(reason, `accepted:\n${body}`);
  assert.match(reason, pattern);
}

test("an awaited call listed under effects is one step of the world, recorded in the history", () => {
  const result = asyncEmits(`export async function f(id: string): Promise<boolean> {
    const link = await getLink(id);
    return link !== null;
  }`, "import ProofciAsync", "namespace Proofci.Effects", "| getLink", "Proofci.Effects.call .getLink id",
    ": Proofci.Effects.Eff Bool := do", "  | .getLink => (Option _root_.world.Link)");
  assert.deepEqual(result.effects["a.ts::f"], ["getLink"]);
  assert.equal(result.signatures["a.ts::f"].async, true);
  assert.equal(result.signatures["a.ts::f"].result.kind, "boolean");
});

test("the world lists only the effects that were awaited, with the argument types", () => {
  const { source } = asyncEmits(`export async function f(id: string): Promise<number> {
    await save(id, "x");
    return await count();
  }`, "| save", "| count", "Js.Str × Js.Str", "Proofci.Effects.call .save (id, (js!\"x\"))");
  assert.doesNotMatch(source, /getLink/);
});

test("a function with no async code is translated as before, without the world", () => {
  const result = run("export function f(a: number) { return a + 1; }");
  assert.doesNotMatch(result.source, /Proofci\.Effects|ProofciAsync/);
});

test("an effect's signature has to be the one in the policy", () => {
  asyncRejects(`export async function f(id: string): Promise<boolean> { return (await getLink(id)) !== null; }`,
    /lists `\(id: string\): Promise<Link \| undefined>`/, {
      effects: [{ ...EFFECTS[0], signature: "(id: string): Promise<Link | undefined>" }] });
});

test("an awaited async function that is not listed is translated, and one that can't be is refused", () => {
  // Its body is part of the proof, so what it does is not left to the world.
  const result = asyncEmits(`export async function f(id: string): Promise<number> { return await count(); }`);
  assert.equal(runAsync(`export async function f(id: string): Promise<number> { return await count(); }`, { effects: [] }).failures["a.ts::f"], undefined);
  assert.deepEqual(result.effects["a.ts::f"], ["count"]);
  const opaque = `export async function count(): Promise<number> { return await Promise.resolve(1); }\n`;
  asyncRejects(`export async function f(id: string): Promise<number> { return await count(); }`, /Promise\.resolve|not supported/, { effects: [], world: opaque });
  asyncRejects(`import { readFile } from "fs/promises";
    export async function f(id: string): Promise<number> { return (await readFile(id)).length; }`, /no source in the package|TypeScript error|Cannot find|effects/, { effects: [] });
});

test("a promise that is never awaited is refused", () => {
  asyncRejects(`export async function f(id: string): Promise<void> { save(id, "x"); }`, /never awaited/);
  asyncRejects(`async function g(id: string): Promise<void> { return; }
    export async function f(id: string): Promise<void> { g(id); }`, /without `await`/);
  asyncRejects(`async function g(id: string): Promise<number> { return 1; }
    export function f(id: string): number { return g(id) as unknown as number; }`, /without `await`|type assertions|not supported/);
});

test("Promise.all, .then and the rest fail closed with a reason", () => {
  asyncRejects(`export async function f(id: string): Promise<void> { await Promise.all([save(id, "a"), save(id, "b")]); }`, /`Promise.all` is not supported yet/);
  asyncRejects(`export async function f(id: string): Promise<void> { await save(id, "a").then(() => 1); }`, /`\.then\(\.\.\.\)` on a promise/);
  asyncRejects(`export async function f(id: string): Promise<void> { await new Promise<void>(r => setTimeout(r, 5)); }`, /await.*call|not supported/);
  asyncRejects(`export async function f(ids: string[]): Promise<void> { for await (const x of ids) { await save(x, "a"); } }`, /for await/);
  asyncRejects(`export async function* f(id: string): Promise<void> { await save(id, "a"); }`, /generators|Promise|TypeScript error/);
});

test("an async function has to write Promise<T> as its return type", () => {
  asyncRejects(`export async function f(id: string) { return await count(); }`, /add a return type of `Promise<number>`/);
});

test("calls through an object or a function-typed parameter are not effects yet", () => {
  asyncRejects(`export async function f(deps: { load: () => Promise<number> }): Promise<number> { return await deps.load(); }`,
    /method.*param|handle|not supported/, {
      effects: [...EFFECTS, { id: "load", param: "deps.load", signature: "(): Promise<number>", kind: "read" }] });
});

test("reading shared state that other code may change after an await is refused", () => {
  const world = `${WORLD}\n`;
  asyncRejects(`let total = 0;\nexport async function f(id: string): Promise<number> { await save(id, "x"); return total; }`, /module-level `let`/);
  asyncRejects(`const cache: string[] = [];\nexport function remember(id: string): void { cache.push(id); }\nexport async function f(id: string): Promise<boolean> { await save(id, "x"); return cache.length > 0; }`,
    /module-level object that other code may change/, { world });
  // Before the first await there is nothing to interleave with, and immutable data never changes.
  asyncEmits(`const LIMIT = 5;\nconst NAMES: readonly string[] = ["a", "b"];\nexport async function f(id: string): Promise<boolean> {
    await save(id, "x");
    return NAMES.length < LIMIT;
  }`);
});

const TABLE = `const LIMITS = { free: 10, pro: 100 };\nconst TIERS = [{ name: "free", cap: 10 }, { name: "pro", cap: 100 }];\n`;
const READS_TABLE = `export async function f(id: string, plan: "free" | "pro"): Promise<boolean> {
  const n = await count();
  return n < (plan === "free" ? LIMITS.free : LIMITS.pro);
}`;

test("a module-level table that nothing changes can be read after an await", () => {
  asyncEmits(`${TABLE}${READS_TABLE}`);
  asyncEmits(`${TABLE}export async function f(id: string, name: string): Promise<number> {
    await save(id, name);
    const tier = TIERS.find(t => t.name === name);
    return tier === undefined ? 0 : tier.cap;
  }`);
  asyncEmits(`const NAMES = ["a", "b", "c"];\nexport async function f(id: string): Promise<boolean> { await save(id, "x"); return NAMES.includes(id); }`);
  asyncEmits(`const NAMES = new Set(["a", "b"]);\nexport async function f(id: string): Promise<boolean> { await save(id, "x"); return NAMES.has(id); }`);
  asyncEmits(`${TABLE}export async function f(id: string): Promise<number> {
    await save(id, "x");
    let n = 0;
    for (const t of TIERS) { n += t.cap; }
    return n + LIMITS.free;
  }`);
});

test("a table that something changes is still refused: a property write, a method, an alias, an escape", () => {
  const refused = extra => asyncRejects(`${TABLE}${extra}\nexport async function f(id: string, plan: "free" | "pro"): Promise<boolean> {
    const n = await count();
    return n < (plan === "free" ? LIMITS.free : LIMITS.pro) + TIERS.length;
  }`, /module-level object that other code may change/);
  refused(`export function raise(): void { LIMITS.free = 1; }`);
  refused(`export function raise(k: "free" | "pro"): void { LIMITS[k] += 1; }`);
  refused(`export function raise(): void { delete (LIMITS as { free?: number }).free; }`);
  refused(`export function raise(): void { TIERS.push({ name: "x", cap: 1 }); }`);
  refused(`export function raise(): void { TIERS[0].cap = 9; }`);
  refused(`export function raise(): void { const t = TIERS[0]; t.cap = 9; }`);
  refused(`export function raise(): void { for (const t of TIERS) { t.cap = 0; } }`);
  refused(`export function raise(): void { TIERS.forEach(t => { t.cap++; }); }`);
  refused(`export function raise(): void { TIERS.sort((a, b) => a.cap - b.cap); }`);
  refused(`function spoil(o: object): void { (o as { free: number }).free = 0; }\nexport function raise(): void { spoil(LIMITS); }`);
  refused(`export function leak(): { free: number; pro: number } { return LIMITS; }`);
  refused(`export const copy = { inner: LIMITS };`);
  refused(`export function raise(): void { Object.assign(LIMITS, { free: 0 }); }`);
  refused(`export function raise(): void { const [first] = TIERS; first.cap = 0; }`);
  refused(`export function raise(): void { const all = TIERS.map(t => t); all[0].cap = 0; }`);
  refused(`export function raise(): void { TIERS.reduce((acc, t) => { acc.cap++; return t; }, { name: "x", cap: 0 }); }`);
  asyncRejects(`const NAMES = new Set(["a"]);\nexport function add(n: string): void { NAMES.add(n); }\nexport async function f(id: string): Promise<boolean> { await save(id, "x"); return NAMES.has(id); }`,
    /module-level object/);
});

test("a table built by a call or from another variable is not known to be untouched", () => {
  asyncRejects(`function make(): { free: number } { return { free: 1 }; }\nconst LIMITS = make();\nexport async function f(id: string): Promise<boolean> { await save(id, "x"); return LIMITS.free > 0; }`, /module-level object/);
  asyncRejects(`const shared = { free: 1 };\nconst LIMITS = { inner: shared };\nexport async function f(id: string): Promise<boolean> { await save(id, "x"); return LIMITS.inner.free > 0; }`, /module-level object/);
  asyncRejects(`let LIMITS = { free: 1 };\nexport async function f(id: string): Promise<boolean> { await save(id, "x"); return LIMITS.free > 0; }`, /module-level `let`/);
});

test("an exported table is checked in every file, and is listed as an assumption", () => {
  const table = `export const LIMITS = { free: 10, pro: 100 };\n`;
  const body = `import { LIMITS } from "./table";\nexport async function f(id: string, plan: "free" | "pro"): Promise<boolean> { const n = await count(); return n < (plan === "free" ? LIMITS.free : LIMITS.pro); }`;
  const ok = runAsync(body, { files: { "table.ts": table } });
  assert.deepEqual(ok.failures, {});
  assert.deepEqual(ok.constantsRelied["a.ts::f"], ["LIMITS"]);
  const bad = runAsync(body, { files: { "table.ts": table, "other.ts": `import { LIMITS as L } from "./table";\nexport function raise(): void { L.free = 1; }\n` } });
  assert.match(bad.failures["a.ts::f"] ?? "accepted: renamed import", /module-level object/);
  const viaNamespace = runAsync(body, { files: { "table.ts": table, "other.ts": `import * as t from "./table";\nexport function raise(): void { t.LIMITS.free = 1; }\n` } });
  assert.match(viaNamespace.failures["a.ts::f"] ?? "accepted: namespace", /module-level object/);
  const escapes = runAsync(body, { files: { "table.ts": table, "other.ts": `import * as t from "./table";\nexport function all(): object { return t; }\n` } });
  assert.match(escapes.failures["a.ts::f"] ?? "accepted: escapes", /module-level object/);
});

test("an exported table is refused only when a file outside the program can reach it", () => {
  const table = `export const LIMITS = { free: 10, pro: 100 };\n`;
  const body = `import { LIMITS } from "./table";\nexport async function f(id: string, plan: "free" | "pro"): Promise<boolean> { const n = await count(); return n < (plan === "free" ? LIMITS.free : LIMITS.pro); }`;
  // A file that never imports the module, or only a test file that does, cannot change it in the running program.
  const unrelated = runAsync(body, { files: { "table.ts": table, "other.ts": `export const c = 1;\nexport const LIMITS_COPY = "LIMITS";\n` } });
  assert.deepEqual(unrelated.failures, {});
  const tested = runAsync(body, { files: { "table.ts": table, "table.test.ts": `import { LIMITS } from "./table";\nLIMITS.free = 0;\n` } });
  assert.deepEqual(tested.failures, {});
  // A barrel that re-exports it hands it to files we can't see.
  const barrel = runAsync(body, { files: { "table.ts": table, "index.ts": `export * from "./table";\n` } });
  assert.match(barrel.failures["a.ts::f"] ?? "accepted: barrel", /module-level object/);
});

test("the caught value: String(e), a template, `e as Error`, instanceof of a built-in class, `catch (e: any)`", () => {
  const caught = (handler, head = "") => asyncEmits(`${head}export async function f(id: string): Promise<string> { try { await save(id, "x"); return "ok"; } catch (e) { ${handler} } }`);
  caught("return e instanceof Error ? e.message : String(e);", "");
  const shown = caught("return `failed: ${e}`;");
  assert.ok(shown.source.includes("Js.Exn.show"));
  caught("return (e as Error).message;");
  caught("throw new Error(`save failed: ${(e as Error).name}`);");
  const klass = caught("if (e instanceof TypeError) { return \"bad\"; } if (e instanceof RangeError) { return \"retry\"; } throw e;");
  assert.match(klass.source, /\.«name» = /);
  asyncEmits(`export async function f(id: string): Promise<string> { try { await save(id, "x"); return "ok"; } catch (e: any) { return e.message; } }`);
  asyncEmits(`export async function f(id: string): Promise<string> { try { await save(id, "x"); return "ok"; } catch (e: unknown) { return e instanceof Error ? e.name : "?"; } }`);
});

test("the caught value: what stays refused", () => {
  const caught = handler => asyncRejects(`export async function f(id: string): Promise<string> { try { await save(id, "x"); return "ok"; } catch (e) { ${handler} } }`, /./);
  caught("return (e as { code: string }).code;");
  caught("return e.stack ?? \"\";");
  caught("if (e instanceof Foo) { return \"foo\"; } return \"no\";");
  caught("return String(e.cause);");
});

test("`any` in an effect's signature can be narrowed in the policy entry", () => {
  const world = `${WORLD}export async function fetchAccount(id: string): Promise<any> { throw new Error("outside"); }
export const fetchRow = async (id: any): Promise<any> => { throw new Error("outside"); };
export interface Account { active: boolean; plan: string }\n`;
  const entries = (changes = {}) => [
    { id: "fetchAccount", call: "world.ts::fetchAccount", signature: "(id: string): Promise<any>", narrowed: "(id: string): Promise<Account | null>", kind: "read", ...changes.fetchAccount },
    { id: "fetchRow", call: "world.ts::fetchRow", signature: "(id: any): Promise<any>", narrowed: "(id: string): Promise<{ count: number; }>", kind: "read", ...changes.fetchRow },
  ];
  const body = `import { fetchAccount, fetchRow } from "./world";\nimport type { Account } from "./world";
export async function f(id: string): Promise<string> {
  const account = await fetchAccount(id);
  if (account === null || !account.active) return "none";
  const row = await fetchRow(id);
  return row.count > 1 ? account.plan : "few";
}`;
  const run = changes => {
    const root = join(dir, `p${count++}`);
    mkdirSync(root);
    writeFileSync(join(root, "world.ts"), world);
    writeFileSync(join(root, "a.ts"), body);
    return translate({ root, module: "M", targets: ["a.ts::f"], requireTypes: true, effects: entries(changes) });
  };
  const ok = run();
  assert.deepEqual(ok.failures, {});
  assert.deepEqual(ok.effectList.map(e => e.narrowed), ["(id: string): Promise<Account | null>", "(id: string): Promise<{ count: number; }>"]);
  assert.ok(ok.source.includes("| .fetchAccount => (Option _root_.world.Account)"), ok.source);
  // Without `narrowed` the `any` still stops it.
  assert.match(run({ fetchAccount: { narrowed: undefined } }).failures["a.ts::f"], /any/);
  // `signature` must still be what the compiler reports for the callee as written.
  assert.match(run({ fetchAccount: { signature: "(id: string): Promise<Account>" } }).failures["a.ts::f"], /no `any` to narrow|lists/);
  assert.match(run({ fetchAccount: { signature: "(id: any): Promise<any>", narrowed: "(id: string): Promise<Account>" } }).failures["a.ts::f"], /has the signature/);
  // A narrowing may change what is `any` and nothing else.
  assert.match(run({ fetchAccount: { narrowed: "(id: number): Promise<Account | null>" } }).failures["a.ts::f"], /changes the type of `id`/);
  assert.match(run({ fetchAccount: { narrowed: "(id: string, extra: string): Promise<Account | null>" } }).failures["a.ts::f"], /same parameters/);
  assert.match(run({ fetchAccount: { narrowed: "(id: string)" } }).failures["a.ts::f"], /return type/);
});

const OBJECTS = `${WORLD}export interface Row { id: string; owner: string }
export interface Db { find(id: string): Promise<Row | null>; remove(id: string): Promise<void> }
export class Mailer { name = "m"; send(to: string, body: string): Promise<void> { throw new Error("outside"); } }
export interface Ctx { db: Db; user: string; mailer: Mailer | null }
export async function audit(mailer: Mailer, id: string): Promise<boolean> { throw new Error("outside"); }\n`;
const OBJECT_EFFECTS = [
  { id: "dbFind", method: "Db#find", signature: "(id: string): Promise<Row | null>", kind: "read" },
  { id: "dbRemove", method: "Db#remove", signature: "(id: string): Promise<void>", kind: "write" },
  { id: "send", method: "Mailer#send", signature: "(to: string, body: string): Promise<void>", kind: "write" },
  { id: "audit", call: "world.ts::audit", signature: "(mailer: Mailer, id: string): Promise<boolean>", kind: "write" },
];
const withObjects = (body, options = {}) => runAsync(`import { audit } from "./world";\nimport type { Db, Mailer, Ctx } from "./world";\n${body}`, { world: OBJECTS, effects: OBJECT_EFFECTS, ...options });

test("an object of a class or library type is an opaque handle: passed around, or the receiver of a listed method", () => {
  const ok = withObjects(`export async function f(db: Db, id: string): Promise<boolean> { const row = await db.find(id); if (!row) return false; await db.remove(id); return true; }`);
  assert.deepEqual(ok.failures, {});
  assert.ok(ok.source.includes("import ProofciAsync"));
  assert.ok(ok.source.includes("| .dbFind => Js.Handle × Js.Str"), ok.source);
  assert.ok(ok.source.includes("Proofci.Effects.call .dbFind (db, id)"), ok.source);
  assert.deepEqual(ok.effectList.map(e => e.params[0]), [{ kind: "handle", name: "Db" }, { kind: "handle", name: "Db" }]);
  for (const body of [
    `export async function f(ctx: Ctx, id: string): Promise<string> { const row = await ctx.db.find(id); return row ? row.owner : ctx.user; }`,
    `export async function f(mailer: Mailer, id: string): Promise<string> { await mailer.send(id, "hi"); await audit(mailer, id); return id; }`,
    `export async function f(mailer: Mailer | null, id: string): Promise<boolean> { if (mailer === null) return false; await mailer.send(id, "x"); return true; }`,
    `export async function f(mailer: Mailer): Promise<Mailer> { await mailer.send("a", "b"); return mailer; }`,
    `export async function f({ db }: Ctx): Promise<void> { await db.remove("x"); }`,
  ]) assert.deepEqual(withObjects(body).failures, {}, body);
});

test("an opaque handle is never looked into, and a method nobody listed is not a call", () => {
  const refused = (body, pattern, options) => {
    const result = withObjects(body, options);
    assert.match(result.failures["a.ts::f"] ?? `accepted:\n${body}`, pattern);
  };
  refused(`export async function f(mailer: Mailer): Promise<string> { return mailer.name; }`, /opaque handles/);
  refused(`export async function f(ctx: Ctx): Promise<boolean> { return ctx.mailer?.name === "m"; }`, /opaque handles/);
  refused(`export async function f(a: Mailer, b: Mailer): Promise<boolean> { return a === b; }`, /only supported on numbers/);
  refused(`export async function f(m: Mailer): Promise<string> { const { name } = m; return name; }`, /opaque handles/);
  refused(`export async function f(db: Db, id: string): Promise<void> { await db.remove(id); await db.find(id); }`, /list it under `effects` as `method: Db#find`/, { effects: OBJECT_EFFECTS.filter(e => e.id !== "dbFind") });
  refused(`export async function f(db: Db, id: string): Promise<void> { await db.find(id); }`, /has the signature/, { effects: OBJECT_EFFECTS.map(e => (e.id === "dbFind" ? { ...e, signature: "(id: number): Promise<Row | null>" } : e)) });
  // Handles belong to async code: a synchronous function that holds one stays unsupported.
  refused(`export function f(m: Mailer): Mailer { return m; }`, /not supported yet/);
});

test("a recursive type is an inductive type in async code too, whichever function declares it first", () => {
  const types = `interface Entry { name: string; parent: Entry | null; children: Entry[] }\n`;
  const ok = asyncEmits(`${types}function depth(e: Entry): number { return e.parent === null ? 0 : 1 + depth(e.parent); }
  export async function f(e: Entry, id: string): Promise<number> {
    await save(id, e.name);
    return e.parent === null ? depth(e) : e.parent.name.length;
  }`);
  assert.match(ok.source, /structure a\.Entry where\n  «name» : Js\.Str\n  parent : \(Option a\.Entry\)\n  children : \(List a\.Entry\)/);
  const rec = asyncEmits(`async function g(n: number): Promise<number> { return n <= 0 ? 0 : await f(n - 1); }
    export async function f(n: number): Promise<number> { await save("a", "b"); return await g(n); }`, "mutual", "partial_fixpoint");
  assert.match(rec.source, /def a\.g [^]*: Proofci\.Effects\.Eff Js\.Num := do[^]*partial_fixpoint/);
});

test("a type that recurs through an inline object type is cut there in async code: the inner value is an opaque handle", () => {
  const types = `interface Entry { name: string; parent: { e: Entry } | null; children: { e: Entry }[] }\n`;
  const ok = asyncEmits(`${types}export async function f(e: Entry, id: string): Promise<boolean> {
    await save(id, e.name);
    return e.parent !== null || e.children.length > 0;
  }`);
  assert.match(ok.source, /where\n  e : Js\.Handle/);
  // The first level is all there is: reading into the inner value is refused.
  asyncRejects(`${types}export async function f(e: Entry, id: string): Promise<string> { await save(id, e.name); return e.parent === null ? "" : e.parent.e.name; }`, /holds a value of the type it sits in/);
  asyncRejects(`${types}export async function f(e: Entry, id: string): Promise<number> { await save(id, e.name); return e.children.filter(c => c.e.name !== "").length; }`, /holds a value of the type it sits in/);
  asyncEmits(`${types}export async function f(id: string): Promise<Entry> { await save(id, "x"); return { name: id, parent: null, children: [] }; }`);
  rejects(`${types}export function f(e: Entry): boolean { return e.parent !== null; }`, /recurs through an inline object type/);
});

test("a recursive type outside async code is an inductive type, with its equality written out", () => {
  const tree = "interface Tree { value: number; children: Tree[] }\n";
  const result = run(`${tree}export function f(t: Tree): number {\n  return t.children.map(c => f(c)).reduce((a, b) => a + b, t.value);\n}`);
  assert.deepEqual(result.failures, {});
  assert.match(result.source, /structure a\.Tree where\n  value : Js\.Num\n  children : \(List a\.Tree\)\nderiving Repr\n/);
  assert.match(result.source, /mutual\ndef a\.Tree\.decEq_0 : \(x y : _root_\.a\.Tree\) → Decidable \(x = y\)/);
  assert.match(result.source, /def a\.Tree\.decEq_1 : \(x y : \(List _root_\.a\.Tree\)\)/);
  assert.match(result.source, /instance a\.Tree\.instDecidableEq : DecidableEq a\.Tree := a\.Tree\.decEq_0/);
  assert.match(result.source, /let tmp\d+ ← a\.f c[\s\S]*partial_fixpoint/);
  const param = result.signatures["a.ts::f"].params[0];
  assert.deepEqual(param.fields[1].type, { kind: "array", item: { kind: "recursive", lean: "a.Tree" } });
  emits(`interface Node { value: number; next: Node | null }
export function f(n: Node): number { return n.next === null ? n.value : n.value + f(n.next); }`, "next : (Option a.Node)", "partial_fixpoint");
  emits(`interface Cell { head: number; tail?: Cell }
export function f(c: Cell, v: number): Cell { return { head: v, tail: c }; }`, "tail : (Option a.Cell)");
  emits(`type Json = { kind: "num"; value: number } | { kind: "arr"; items: Json[] } | { kind: "pair"; left: Json; right: Json };
export function f(j: Json): number {
  switch (j.kind) {
    case "num": return 1;
    case "arr": return j.items.reduce((n, x) => n + f(x), 1);
    case "pair": return f(j.left) + f(j.right);
  }
}`, "| pair (left : a.Json) (right : a.Json)", "| .num .., .arr .. => isFalse", "| .pair a0 a1, .pair b0 b1 =>");
  emits(`interface Entry { name: string; parent: Entry | null; children: Entry[] }
export function f(e: Entry): string { return e.parent === null ? e.name : f(e.parent); }`, "parent : (Option a.Entry)");
});

test("declared types that hold each other are one mutual block; a recursive type is refused where its Lean type would be empty", () => {
  rejects("interface R { next: R } export function f(r: R) { return 1; }", /no finite value/);
  rejects(`type E = { kind: "add"; left: E; right: E } | { kind: "neg"; inner: E };
export function f(e: E) { return 1; }`, /no finite value/);
  emits("interface A { b: B | null } interface B { a: A } export function f(a: A) { return a.b === null ? 0 : 1; }", "mutual\nstructure a.B where", "instance a.A.instDecidableEq : DecidableEq a.A := a.B.decEq_1");
  rejects("interface A { b: B } interface B { a: A } export function f(a: A) { return 1; }", /no finite value/);
  rejects("interface T { kids: { node: T }[] } export function f(t: T) { return 1; }", /recurs through an inline object type/);
  rejects("interface T { kids: Map<string, T> } export function f(t: T) { return 1; }", /holds itself inside/);
  rejects("interface T { pair: [T, number] | null } export function f(t: T) { return 1; }", /not supported/);
  rejects("interface T { kids: Set<T> } export function f(t: T) { return 1; }", /can be keys/);
  // A Lean value is finite: writes that could tie a JavaScript value into a cycle are refused.
  rejects(`interface Item { value: number; next: Item | null }
export function f(list: Item | null, value: number): Item {
  const item: Item = { value, next: list };
  if (value === 4242) item.next = item;
  return item;
}`, /changed in place/);
  rejects("interface Item { value: number; next: Item | null } export function f(list: Item): Item { list.next = list; return list; }", /changed in place/);
  // Lean equality is structural; JavaScript compares objects by identity, also inside a union.
  rejects("interface Item { value: number; next: Item | null } export function f(xs: (Item | null)[], x: Item) { return xs.includes(x); }", /compares identity/);
  rejects(`type J = { kind: "n"; v: number } | { kind: "l"; items: J[] }; export function f(xs: J[], x: J) { return xs.indexOf(x); }`, /compares identity/);
});

test("a read after an await in a loop counts as after", () => {
  asyncRejects(`const cache: string[] = [];\nexport function remember(id: string): void { cache.push(id); }\nexport async function f(ids: string[]): Promise<number> {
    let n = 0;
    for (const id of ids) {
      n += cache.length;
      await save(id, "x");
    }
    return n;
  }`, /module-level object/);
});

test("the lost-update pattern is refused: read shared state, await, write it back", () => {
  asyncRejects(`let stored = 0;\nexport async function f(id: string): Promise<number> {
    const before = stored;
    await save(id, "x");
    stored = before + 1;
    return stored;
  }`, /module-level `let`|module-level/);
});

test("a function that reads a mutable argument after an await says so; primitives and readonly types don't", () => {
  const first = asyncEmits(`interface Who { id: string; tags: string[] }
    export async function f(who: Who, n: number): Promise<boolean> {
      const link = await getLink(who.id);
      return link !== null && who.tags.length > n;
    }`);
  assert.deepEqual(first.argumentsRelied["a.ts::f"], ["who"]);
  const second = asyncEmits(`interface Who { readonly id: string; readonly tags: readonly string[] }
    export async function f(who: Who, n: number): Promise<boolean> {
      const link = await getLink(who.id);
      return link !== null && who.tags.length > n;
    }`);
  assert.deepEqual(second.argumentsRelied["a.ts::f"], []);
  const third = asyncEmits(`export async function f(id: string, n: number): Promise<boolean> {
      const link = await getLink(id);
      return link !== null && n > 1;
    }`);
  assert.deepEqual(third.argumentsRelied["a.ts::f"], []);
  // Read before the await only: nothing to rely on.
  const fourth = asyncEmits(`interface Who { id: string; tags: string[] }
    export async function f(who: Who): Promise<boolean> {
      const n = who.tags.length;
      const link = await getLink(who.id);
      return link !== null && n > 1;
    }`);
  assert.deepEqual(fourth.argumentsRelied["a.ts::f"], []);
});

test("a callee's reliance on arguments and its effects reach the caller", () => {
  const result = asyncEmits(`interface Who { id: string; tags: string[] }
    async function g(who: Who): Promise<boolean> { const l = await getLink(who.id); return l !== null && who.tags.length > 1; }
    export async function f(w: Who): Promise<boolean> { return await g(w); }`);
  assert.deepEqual(result.effects["a.ts::f"], ["getLink"]);
  assert.deepEqual(result.argumentsRelied["a.ts::f"], ["g: who"]);
});

test("throw, try, catch and finally are outcomes of the computation", () => {
  asyncEmits(`export async function f(id: string): Promise<void> {
    if (id === "") throw new Error("empty id");
    await save(id, "x");
  }`, "Js.Eff.throw ({ «name» := (js!\"Error\"), message := (js!\"empty id\") } : Js.Exn)");
  asyncEmits(`export async function f(id: string): Promise<string> {
    try {
      const link = await getLink(id);
      return link === null ? "none" : link.id;
    } catch (e) {
      if (e instanceof Error) return e.message;
      throw e;
    }
  }`, "Js.Eff.tryCatch", "(fun e => do", "e.message", "Js.Eff.throw e");
  asyncEmits(`export async function f(id: string): Promise<number> {
    try {
      return await count();
    } finally {
      await save(id, "done");
    }
  }`, "Js.Eff.tryFinally");
  asyncRejects(`export async function f(id: string): Promise<void> { throw "text"; }`, /only `throw new Error\(message\)`/);
  asyncRejects(`export async function f(id: string): Promise<void> { throw new Error(1 as unknown as string, { cause: id }); }`, /options|type assertions/);
  asyncRejects(`class E extends Error { constructor(m: string) { super(m); this.name = "E"; } }
    export async function f(id: string): Promise<void> { throw new E("x"); }`, /only `throw new Error\(message\)`/);
  asyncRejects(`export async function f(id: string): Promise<string> {
    try { await save(id, "x"); return "a"; } catch (e) { if (e instanceof Error) return e.stack ?? ""; throw e; }
  }`, /only `message` and `name`|not supported/);
});

test("an await inside a loop keeps the history in the loop's state", () => {
  asyncEmits(`export async function f(ids: string[]): Promise<number> {
    let n = 0;
    for (const id of ids) {
      const link = await getLink(id);
      if (link !== null) n += 1;
    }
    return n;
  }`, "Js.Eff.loop", ": Proofci.Effects.Eff (");
  asyncEmits(`export async function f(limit: number): Promise<number> {
    let tries = 0;
    while (tries < limit) {
      if ((await count()) > 2) return tries;
      tries += 1;
    }
    return -1;
  }`, "Js.Eff.loop");
});

test("an await in a short-circuited position runs only when the left side lets it", () => {
  asyncEmits(`export async function f(id: string, ok: boolean): Promise<boolean> {
    return ok && (await getLink(id)) !== null;
  }`, "if ok = true then");
});

test("a failed async target leaves a declaration the contract can still use", () => {
  const result = runAsync(`export async function f(id: string): Promise<void> { await Promise.all([save(id, "a")]); }`);
  assert.ok(result.failures["a.ts::f"]);
  assert.match(result.source, /axiom a\.f \(id : Js\.Str\) : Proofci\.Effects\.Eff Unit/);
  assert.match(result.source, /import ProofciAsync/);
});

test("an effect can be a project function whose body is never read", () => {
  const world = `${WORLD}\nexport async function weird(id: string): Promise<number> { return [1].reduce((a, b) => a + b, 0) + (await new Promise<number>(r => r(1))); }\n`;
  asyncEmits(`export async function f(id: string): Promise<number> { return await count(); }`);
  void world;
});

test("library models: Number(), Array.isArray, padStart and padEnd", () => {
  emits("export function f(a: string) { return Number(a); }", "Js.numOfStr a");
  emits("export function f(a: boolean) { return Number(a); }", "Js.boolNum a");
  emits("export function f(a: number) { return Number(a) + 1; }", "Js.add a");
  emits("export function f(a: string[]) { return Array.isArray(a); }", "Js.isArray a");
  emits("export function f(a: number[] | null) { return Array.isArray(a); }", "Option.isSome a");
  emits("export function f(a: string) { return a.padStart(2, \"0\"); }", "Js.padStart a", "js!\"0\"");
  emits("export function f(a: string, n: number) { return a.padEnd(n); }", "Js.padEnd a n (js!\" \")");
  emits("export function f(a?: string) { return a?.trim().padStart(3, \"*\"); }", "Js.padStart");
  // A redundant `?.` on a receiver TypeScript knows is non-nullable still dispatches.
  emits("export function f(a: string): string { return a?.trim(); }", "Js.trim");
  // `??` on a left that can't be missing emits it plainly — no `some`/`none` match.
  emits("export function f(t: string, fb: string) { return t?.trim() ?? fb; }", "Js.trim t");
  // An index read types as `string` but still emits `Js.at_`, an Option: `??` keeps the match.
  emits("export function f(xs: string[], fb: string) { return xs[0] ?? fb; }", "match (Js.at_ xs", "| some value");
  // `m.missing` on an index signature types as `number` but emits `Js.recGet`,
  // an Option — the key may be absent at runtime: `??` keeps the match.
  emits("export function f(m: Record<string, number>): number { return m.missing ?? 0; }", "Js.recGet m", "match");
  // `v?.at(0)` is `undefined` both on a missing `v` and out of bounds: the
  // `Js.strAt` Option is the result itself, not wrapped in another `some`.
  emits("export function f(v?: string): boolean { return v!?.at(0) === undefined; }", "Js.strAt", "| none => Result.ok none");
  // `x!?.trim()`: the `!` doesn't lift the `?.` — a missing value still skips.
  emits("export function f(v?: string) { return v!?.trim(); }", "match v", "Js.trim");
  rejects("export function f(a?: string) { return Number(a); }", /isn't to a function/);
  rejects("export function f(a: { x: number }) { return Array.isArray(a); }", /typed as arrays/);
  rejects("export function f(a: string) { return a.padStart(2, \"0\", 1 as never); }", /arguments/);
});

test("records of dynamic keys", () => {
  emits("export function f(r: Record<string, number>, k: string): number { return r[k] ?? 0; }", "Js.recGet r k");
  emits("export function f(r: { [k: string]: string }, k: string): boolean { return k in r; }", "Js.recHas r k");
  emits("export function f(r: Record<string, number>): string[] { return Object.keys(r); }", "List.map Prod.fst r");
  emits("export function f(r: Record<string, number>): number[] { return Object.values(r); }", "List.map Prod.snd r");
  emits("export function f(r: Record<string, number>): number { return r.id ?? 0; }", "Js.recGet r (js!\"id\")");
  emits("export function f(xs: string[]): Record<string, number> { const out: Record<string, number> = {}; for (const x of xs) { out[x] = 1; } return out; }", "Js.recSet");
  emits("export function f(r: Record<string, number>, k: string): Record<string, number> { const c = { ...r }; c[k] = 1; return c; }", "Js.recSet c k");
  rejects("export function f(r: Record<number, string>): number { return 0; }", /number or symbol keys/);
  rejects("export function f(r: Record<string, number | undefined>, k: string): boolean { return r[k] === undefined; }", /may be `null` or `undefined`/);
  rejects("interface T { [k: string]: T }\nexport function f(t: T): number { return Object.keys(t).length; }", /holds itself/);
  emits("export function f(xs: string[]): string[] { const out: Record<string, number> = {}; for (const x of xs) { out[x] = 1; } return Object.keys(out); }", "List.map Prod.fst");
  emits("export function f(xs: string[]): number[] { const out: Record<string, number> = {}; for (const x of xs) { out[x] = 1; } return Object.values(out); }", "List.map Prod.snd");
  emits("export function f(xs: string[], k: string): boolean { const out: Record<string, number> = {}; for (const x of xs) { out[x] = 1; } return k in out; }", "Js.recHas");
  rejects("export function f(xs: string[]): number[][] { const out: Record<string, number[]> = {}; for (const x of xs) { out[x] = []; } return Object.values(out); }", /changed in place/);
  rejects("export function f(r: Record<string, number>): number { return Object.entries(r).length; }", /`Object.entries` is not supported yet/);
  rejects("export function f(r: Record<string, number>): void { r.a = 1; }", /may be shared with the caller/);
  rejects("export function f(r: Record<string, number>, k: number): number { return r[k] ?? 0; }", /string keys/);
  rejects("export function f(r: Record<string, number>): Record<string, number> { return { a: 1, ...r }; }", /built empty/);
  rejects("interface A { a: number }\nexport function f(x: A): boolean { return \"a\" in x; }", /`in` is only supported/);
  rejects("interface A { a: number }\nexport function f(x: A): string[] { return Object.keys(x); }", /`Object.keys` is only supported/);
});

test("regular expressions of the modelled subset", () => {
  emits("export function f(s: string): boolean { return /^[a-z]+$/i.test(s); }", "Js.reTest (Js.Re.seq Js.Re.bol");
  emits("const DIGITS = /\\d+/;\nexport function f(s: string): boolean { return DIGITS.test(s); }", "Js.reTest");
  emits("export function f(s: string): string { return s.replace(/a|b/g, \"-\"); }", "Js.reReplace (Js.Re.alt (Js.Re.chr 97) (Js.Re.chr 98)) false true");
  emits("export function f(s: string): string { return s.replaceAll(/x*/g, \"\"); }", "Js.reReplace (Js.Re.star (Js.Re.chr 120)) false true");
  emits("export function f(s: string): string[] { return s.split(/,\\s*/); }", "Js.reSplit");
  emits("export function f(s: string): boolean { return s.match(/a?b/) !== null; }", "Js.reTest (Js.Re.seq (Js.Re.opt (Js.Re.chr 97)) (Js.Re.chr 98)) false");
  emits("export function f(s: string): number { if (s.match(/^x/) === null) return 0; return 1; }", "Js.reTest");
});

test("regular expressions outside the subset are refused", () => {
  rejects("export function f(s: string): boolean { return /a/m.test(s); }", /uses the flag `m`/);
  rejects("export function f(s: string): boolean { return /(a)\\1/.test(s); }", /backreference/);
  rejects("export function f(s: string): boolean { return /a(?=b)/.test(s); }", /lookahead or lookbehind/);
  rejects("export function f(s: string): boolean { return /a{2}/.test(s); }", /counted repeat/);
  rejects("export function f(s: string): boolean { return /a+?/.test(s); }", /lazy repeat/);
  rejects("export function f(s: string): boolean { return /\\bx/.test(s); }", /`\\b` or `\\B`/);
  rejects("const R = /a/g;\nexport function f(s: string): boolean { return R.test(s); }", /lastIndex/);
  rejects("const R = /a/;\nR.compile(\"b\");\nexport function f(s: string): boolean { return R.test(s); }", /uses it only with/);
  rejects("export const R = /a/;\nexport function f(s: string): boolean { return R.test(s); }", /uses it only with/);
  rejects("export function f(s: string): string { return s.replaceAll(/a/, \"b\"); }", /flag `g`/);
  rejects("export function f(s: string): string[] { return s.split(/(,)/); }", /capturing groups/);
  rejects("export function f(s: string): string[] | null { return s.match(/a/); }", /compared with `null`/);
  rejects("export function f(s: string): boolean { let r = /a/; r = /b/; return r.test(s); }", /RegularExpressionLiteral/);
  rejects("export function f(s: string): string { return s.replace(/a/, m => m); }", /string replacement/);
});

test("library models: at, lastIndexOf, repeat, flat, flatMap and findIndex", () => {
  emits("export function f(a: string[]): number { return a.lastIndexOf(\"x\"); }", "Js.lastIndexOf a");
  emits("export function f(a: number[], i: number): number | undefined { return a.at(i); }", "Js.atRel a i");
  emits("export function f(a: string, i: number): string | undefined { return a.at(i); }", "Js.strAt a i");
  emits("export function f(a: string, n: number): string { return a.repeat(n); }", "Js.strRepeat a n");
  emits("export function f(a: number[][]): number[] { return a.flat(); }", "Js.flat a");
  emits("export function f(a: number[]): number[] { return a.flatMap(x => [x, x]); }", "Js.map", "Js.flat");
  emits("export function f(a: number[]): number { return a.findIndex(x => x > 2); }", "Js.findIndex");
  rejects("export function f(a: (number | null)[]): number | null | undefined { return a.at(0); }", /`at` on an array that may hold/);
  rejects("export function f(a: number[]): number[] { return a.flatMap(x => x + 1); }", /returns an array/);
  rejects("export function f(a: number[]): number { return a.lastIndexOf(1, 2); }", /start index/);
  rejects("export function f(a: number[][][]): number[] { return a.flat(2); }", /without a depth/);
});

test("a failed target's declaration-file dependency does not stop the Node comparison", async () => {
  const repo = join(dir, "mixed-declaration-batch");
  mkdirSync(join(repo, "node_modules/pkg"), { recursive: true });
  writeFileSync(join(repo, "node_modules/pkg/package.json"), '{"name":"pkg","types":"index.d.ts"}');
  writeFileSync(join(repo, "node_modules/pkg/index.d.ts"), "export declare const value: number;\n");
  writeFileSync(join(repo, "good.ts"), "export function good(x: number): number { return x + 1; }\n");
  writeFileSync(join(repo, "bad.ts"), `import { value } from "pkg";
export function bad(x: number): number { return x + value; }
`);
  const result = translate({ root: repo, module: "M", targets: ["good.ts::good", "bad.ts::bad"] });
  assert.deepEqual(Object.keys(result.signatures), ["good.ts::good"]);
  assert.match(result.failures["bad.ts::bad"], /outside the translated package/);
  assert.ok(result.files.includes("node_modules/pkg/index.d.ts"));
  const out = join(dir, "mixed-declaration-batch-out");
  mkdirSync(out);
  const { skipped } = await differential({ root: repo, out, module: "M", signatures: result.signatures,
    files: result.files, imports: result.imports, cases: 3 });
  assert.deepEqual(skipped, []);
});

test("the Node comparison runs only what the target reaches", async () => {
  const repo = join(dir, "isolate");
  mkdirSync(repo, { recursive: true });
  writeFileSync(join(repo, "a.ts"), `class Boom { constructor() { throw new Error("unrelated") } }
const boom = new Boom();
const STEP = 3;
function helper(a: number): number { return a + STEP; }
export function f(a: number): number { return helper(a); }
export function unrelated(): unknown { return boom; }
`);
  const result = translate({ root: repo, module: "M", targets: ["a.ts::f"] });
  assert.deepEqual(result.failures, {});
  const out = join(dir, "isolate-out");
  mkdirSync(out);
  const { skipped } = await differential({ root: repo, out, module: "M", signatures: result.signatures, files: result.files, imports: result.imports, cases: 3 });
  assert.deepEqual(skipped, []);
  const replay = readFileSync(join(out, "Differential.lean"), "utf8");
  assert.equal(replay.match(/#eval/g).length, 3);
  const emitted = readFileSync(join(out, "js/a.mjs"), "utf8");
  assert.ok(!emitted.includes("Boom"), emitted);
  assert.ok(emitted.includes("helper"));
});

test("a workspace import outside the package resolves to a stand-in inside out/", async () => {
  const repo = join(dir, "ws");
  const sibling = join(dir, "ws-other");
  mkdirSync(join(repo, "src"), { recursive: true });
  mkdirSync(join(sibling, "lib"), { recursive: true });
  writeFileSync(join(sibling, "lib/x.ts"), "export const SINCE = 7n;\n");
  writeFileSync(join(repo, "src/a.ts"), `import { SINCE } from "../../ws-other/lib/x";
export function f(a: bigint): bigint { return a + SINCE; }
`);
  const result = translate({ root: repo, module: "M", targets: ["src/a.ts::f"] });
  const out = join(dir, "ws-out");
  mkdirSync(out);
  const files = result.files.filter(f => !f.includes("ws-other"));
  await differential({ root: repo, out, module: "M", signatures: result.signatures, files, imports: result.imports, cases: 3 });
  const emitted = readFileSync(join(out, "js/src/a.mjs"), "utf8");
  assert.match(emitted, /from "\.\.\/__stand_in_\d+\.mjs"/);
  assert.ok(!emitted.includes("differential/differential"), emitted);
});

test("a string method dispatches on a string-literal union receiver via `toJsStr`", () => {
  // cal.com: `key.split("_")` where `key: IntervalLimitKey` is
  // `keyof IntervalLimit`; an explicit `type K = "a" | "b"` is a Lean enum,
  // converted to text by its generated `toJsStr`.
  emits("interface IntervalLimit { DAY: number; WEEK: number }\n"
    + "type IntervalLimitKey = keyof IntervalLimit;\n"
    + "export function f(key: IntervalLimitKey) { return key.split(\"_\"); }",
    "Js.split");
  emits("type K = \"a\" | \"b\";\nexport function f(k: K) { return k.split(\"_\"); }",
    ".toJsStr k", "Js.split");
});

test("a method on an index read throws like JS on a missing value", () => {
  // cal.com: `locationName[0].toUpperCase()` — `noUncheckedIndexedAccess` types
  // the read `string | undefined`, and a method call on a missing receiver is a
  // TypeError in JS: `Js.unwrapPanic` (`.panic`), not `Js.unwrap` (`.undef`,
  // kept for `!`/`as`, where JS carries on).
  emits("export function f(locationName: string[]) { return locationName[0].toUpperCase(); }",
    "Js.unwrapPanic", "Js.toUpper");
  // `""[0]` is `undefined` in JS: `.toUpperCase()` throws — `.panic`, agreed.
  emits("export function f(s: string) { return s[0].toUpperCase(); }",
    "Js.unwrapPanic", "Js.toUpper");
  emits("export function f(xs: string[][]) { return xs[0].includes(\"a\"); }",
    "Js.unwrapPanic", "Js.includes");
});

test("a string-literal union value converts to `Js.Str` for `includes` and `Set.has`", () => {
  emits("type K = \"a\" | \"b\";\nexport function f(k: K) { return [\"a\", \"b\"].includes(k); }",
    "Js.includes", ".toJsStr k");
  emits("type K = \"a\" | \"b\";\nexport function f(k: K) { return new Set([\"a\", \"b\"]).has(k); }",
    "Js.setHas", ".toJsStr k");
});

test("a method on any other union receiver is refused plainly", () => {
  rejects("interface P { a: number }\nexport function f(xs: P[]) { return xs[0].toString(); }",
    /a method call on a `P \| undefined` receiver is only supported/);
});


// -------------------------------------------------------------------------------- Effect promises

function effectPromiseProject(body, target = "f") {
  const root = join(dir, `p${count++}`);
  mkdirSync(root);
  writeFileSync(join(root, "package.json"), `{"type":"module","dependencies":{"effect":"4.1.5"}}\n`);
  writeFileSync(join(root, "world.ts"), `export async function getCount(id: string): Promise<number> { throw new Error("outside"); }\n`);
  writeFileSync(join(root, "a.ts"), `import { Effect, Schema } from "effect";\nimport { getCount } from "./world";\nclass LoadError extends Schema.TaggedError<LoadError>()("LoadError", { message: Schema.String }) {}\n${body}\n`);
  symlinkSync(join(dirname(fileURLToPath(import.meta.url)), "node_modules"), join(root, "node_modules"), "dir");
  const effects = [{ id: "getCount", call: "world.ts::getCount", signature: "(id: string): Promise<number>", kind: "read" }];
  return { root, result: translate({ root, module: "M", targets: [`a.ts::${target}`], requireTypes: true, effects }) };
}

function effectPromiseObjectProject(body, target = "f") {
  const root = join(dir, `p${count++}`);
  mkdirSync(root);
  writeFileSync(join(root, "package.json"), `{"type":"module","dependencies":{"effect":"4.1.5"}}\n`);
  writeFileSync(join(root, "world.ts"), `export async function getCount(rec: { x: number }): Promise<number> { return rec.x; }\nexport async function getX(x: number): Promise<number> { return x; }\n`);
  writeFileSync(join(root, "a.ts"), `import { Effect, Schema } from "effect";\nimport { getCount, getX } from "./world";\nclass LoadError extends Schema.TaggedError<LoadError>()("LoadError", { message: Schema.String }) {}\n${body}\n`);
  symlinkSync(join(dirname(fileURLToPath(import.meta.url)), "node_modules"), join(root, "node_modules"), "dir");
  const effects = [
    { id: "getCount", call: "world.ts::getCount", signature: "(rec: { x: number; }): Promise<number>", kind: "read" },
    { id: "getX", call: "world.ts::getX", signature: "(x: number): Promise<number>", kind: "read" },
  ];
  return { root, result: translate({ root, module: "M", targets: [`a.ts::${target}`], requireTypes: true, effects }) };
}

function effectPromiseMethodProject(body, target = "f", openMediaFileExtra = "") {
  const root = join(dir, `p${count++}`);
  mkdirSync(root);
  writeFileSync(join(root, "package.json"), `{"type":"module","dependencies":{"effect":"4.1.5"}}\n`);
  writeFileSync(join(root, "world.ts"), `export interface Stats { size: bigint }\nexport interface StatOptions { bigint: true }\nexport interface FileHandle { stat(options: StatOptions): Promise<Stats> }\nexport interface OpenMediaFile { readonly handle: FileHandle;${openMediaFileExtra} }\n`);
  writeFileSync(join(root, "a.ts"), `import { Effect, Schema } from "effect";\nimport type { FileHandle, OpenMediaFile, Stats } from "./world";\n${body}\n`);
  symlinkSync(join(dirname(fileURLToPath(import.meta.url)), "node_modules"), join(root, "node_modules"), "dir");
  const effects = [{ id: "stat", method: "FileHandle#stat", signature: "(options: StatOptions): Promise<Stats>", kind: "read" }];
  return { root, result: translate({ root, module: "M", targets: [`a.ts::${target}`], requireTypes: true, effects }) };
}

test("Effect.tryPromise around a declared operation is one oracle step with a typed rejection", () => {
  const { result } = effectPromiseProject(`export function f(id: string): Effect.Effect<number, LoadError> {
    return Effect.gen(function* () {
      const n = yield* Effect.tryPromise({ try: () => getCount(id), catch: u => new LoadError({ message: u instanceof Error ? u.message : "bad" }) });
      return n + 1;
    });
  }`);
  assert.deepEqual(result.failures, {});
  assert.match(result.source, /Js\.Eff\.tryCatch \(Proofci\.Effects\.call \.getCount id\)/);
  assert.match(result.source, /Js\.Eff\.fail \(Proofci\.Effects\.Failure\.LoadError/);
  assert.match(result.source, /e_u\.message/);
  assert.deepEqual(result.effects["a.ts::f"], ["getCount"]);
  assert.equal(result.effectList[0].id, "getCount");
});

test("Effect.promise maps fulfilment and treats rejection as a defect", () => {
  const { result } = effectPromiseProject(`export function f(id: string): Effect.Effect<number> {
    return Effect.promise(() => getCount(id));
  }`);
  assert.deepEqual(result.failures, {});
  assert.match(result.source, /Js\.Eff\.tryCatch \(Proofci\.Effects\.call \.getCount id\) \(fun _ => Js\.Eff\.die\)\)/);
});

test("Effect promise arguments accept pure string expressions", () => {
  for (const expression of ['id + "x"', '`${id}x`', "id.slice(1)"]) {
    const { result } = effectPromiseProject(`export function f(id: string): Effect.Effect<number> {
      return Effect.promise(() => getCount(${expression}));
    }`);
    assert.deepEqual(result.failures, {}, expression);
    assert.deepEqual(result.effects["a.ts::f"], ["getCount"]);
  }
});

test("Effect promise operation captures that can change before the thunk runs are refused", () => {
  const bodies = [
    [`export function f(id: string): Effect.Effect<number> {
  let key = id;
  const pending = Effect.promise(() => getCount(key));
  key = "changed";
  return pending;
}`],
    [`export function f(id: string): Effect.Effect<number, LoadError> {
  let key = id;
  const pending = Effect.tryPromise({ try: () => getCount(key), catch: u => new LoadError({ message: "bad" }) });
  key = "changed";
  return pending;
}`],
  ];
  for (const [body] of bodies) {
    const { result } = effectPromiseProject(body);
    const reason = result.failures["a.ts::f"] ?? result.fatal;
    assert.ok(reason, `accepted:
${body}`);
    assert.match(reason, /captures .*can change before the promise runs/);
  }
});

test("Effect promise captures must be bound where the effect is constructed", () => {
  for (const body of [
    `export function f(id: string): Effect.Effect<number> {
  const pending = Effect.promise(() => getCount(key));
  const key = id;
  return pending;
}`,
    `export function f(id: string): Effect.Effect<number, LoadError> {
  const pending = Effect.tryPromise({ try: () => getCount(id), catch: u => new LoadError({ message: key }) });
  const key = id;
  return pending;
}`,
  ]) {
    const { result } = effectPromiseProject(body);
    assert.match(result.failures["a.ts::f"] ?? result.fatal ?? `accepted:
${body}`, /not yet bound where the effect is constructed/);
  }
});

test("Effect promise ordinary object captures are refused even without an in-file write", () => {
  const bodies = [
    [`export function f(rec: { x: number }): Effect.Effect<number> {
  return Effect.promise(() => getCount(rec));
}`, /captures `rec`/],
    [`export function f(rec: { x: number }): Effect.Effect<number> {
  const alias = rec;
  return Effect.promise(() => getCount(alias));
}`, /captures `alias`/],
    [`export function f(rec: { x: number }): Effect.Effect<number> {
  const box = { rec };
  return Effect.promise(() => getCount(box.rec));
}`, /captures `box`/],
    [`export function f(rec: { readonly x: number }): Effect.Effect<number> {
  return Effect.promise(() => getCount(rec));
}`, /captures `rec`/],
    [`export function f(rec: { x: number }): Effect.Effect<number> {
  return Effect.promise(() => getCount({ x: rec.x }));
}`, /captures `rec`/],
    [`export function f(rec: { x: number }): Effect.Effect<number, LoadError> {
  return Effect.tryPromise({ try: () => getCount({ x: 1 }), catch: u => new LoadError({ message: String(rec.x) }) });
}`, /captures `rec`/],
  ];
  for (const [body, pattern] of bodies) {
    const { result } = effectPromiseObjectProject(body);
    const reason = result.failures["a.ts::f"] ?? result.fatal;
    assert.ok(reason, `accepted:\n${body}`);
    assert.match(reason, /captures .*can change before the (promise|mapper) runs/);
    assert.match(reason, pattern);
    assert.match(reason, /object data whose contents can change outside the model/);
  }

  for (const body of [
    `export function f(): Effect.Effect<number> {
  return Effect.promise(() => getCount({ x: 1 }));
}`,
    `export function f(rec: { x: number }): Effect.Effect<number> {
  const x = rec.x;
  return Effect.promise(() => getX(x));
}`,
  ]) {
    const { result } = effectPromiseObjectProject(body);
    assert.deepEqual(result.failures, {}, body);
  }
});

test("Effect promise primitive captures written through destructuring or iteration are refused", () => {
  const destructuring = [
    `export function f(key: string): Effect.Effect<number> {
  const pending = Effect.promise(() => getCount(key));
  [key] = ["changed"];
  return pending;
}`,
    `export function f(key: string): Effect.Effect<number> {
  const pending = Effect.promise(() => getCount(key));
  ({ key } = { key: "changed" });
  return pending;
}`,
  ];
  for (const body of destructuring) {
    const { result } = effectPromiseProject(body);
    assert.match(result.failures["a.ts::f"] ?? result.fatal ?? `accepted:
${body}`, /captures `key`, which can change before the promise runs/);
  }

  const unrelated = effectPromiseProject(`export function f(id: string): Effect.Effect<number> {
  let key = id;
  const pending = Effect.promise(() => getCount(id));
  [key] = ["changed"];
  return pending;
}`).result;
  assert.match(unrelated.failures["a.ts::f"] ?? unrelated.fatal ?? "accepted unrelated destructuring", /this write is not supported yet/);

  for (const write of [`for (key of ["changed"]) {}`, `for (key in { changed: 1 }) {}`]) {
    const body = `export function f(key: string): Effect.Effect<number> {
  const pending = Effect.promise(() => getCount(key));
  ${write}
  return pending;
}`;
    const { result } = effectPromiseProject(body);
    assert.match(result.failures["a.ts::f"] ?? result.fatal ?? `accepted:
${body}`, /captures `key`, which can change before the promise runs/);
  }
});

test("the pinned Effect runtime reads a promise capture when the thunk runs", async () => {
  let key = "initial";
  const operation = async id => id;
  const pending = Effect.promise(() => operation(key));
  key = "changed";
  assert.equal(await Effect.runPromise(pending), "changed");

  const { result } = effectPromiseProject(`export function f(id: string): Effect.Effect<number> {
    let key = id;
    const pending = Effect.promise(() => getCount(key));
    key = "changed";
    return pending;
  }`);
  assert.match(result.failures["a.ts::f"] ?? result.fatal ?? "", /captures `key`, which can change before the promise runs/);
});

test("the pinned Effect runtime reads object contents when the promise thunk runs", async () => {
  const rec = { x: 1 };
  const operation = async value => value.x;
  const pending = Effect.promise(() => operation(rec));
  rec.x = 2;
  assert.equal(await Effect.runPromise(pending), 2);

  const { result } = effectPromiseObjectProject(`export function f(rec: { x: number }): Effect.Effect<number> {
    return Effect.promise(() => getCount(rec));
  }`);
  assert.match(result.failures["a.ts::f"] ?? result.fatal ?? "", /captures `rec`, which can change before the promise runs/);
});

test("the pinned Effect runtime reads a tryPromise mapper capture when the mapper runs", async () => {
  class PinnedError extends Schema.TaggedError()("PinnedError", { message: Schema.String }) {}
  let key = "initial";
  const pending = Effect.tryPromise({ try: () => Promise.reject(new Error("bad")), catch: () => new PinnedError({ message: key }) });
  key = "changed";
  assert.equal((await Effect.runPromise(Effect.flip(pending))).message, "changed");

  const { result } = effectPromiseProject(`export function f(id: string): Effect.Effect<number, LoadError> {
    let key = id;
    const pending = Effect.tryPromise({ try: () => getCount(id), catch: u => new LoadError({ message: key }) });
    key = "changed";
    return pending;
  }`);
  assert.match(result.failures["a.ts::f"] ?? result.fatal ?? "", /rejection mapper captures `key`, which can change before the mapper runs/);
});

test("the pinned Effect runtime reads transitive mapper state when the mapper runs", async () => {
  class PinnedError extends Schema.TaggedError()("PinnedError", { message: Schema.String }) {}
  const state = { suffix: "initial" };
  const prefix = id => id + state.suffix;
  const pending = Effect.tryPromise({ try: () => Promise.reject(new Error("bad")), catch: () => new PinnedError({ message: prefix("x") }) });
  state.suffix = "changed";
  assert.equal((await Effect.runPromise(Effect.flip(pending))).message, "xchanged");

  const { result } = effectPromiseProject(`const state = { suffix: "initial" };
export function setSuffix(next: string): void { state.suffix = next; }
function prefix(id: string): string { return id + state.suffix; }
export function f(id: string): Effect.Effect<number, LoadError> {
  return Effect.tryPromise({ try: () => getCount(id), catch: u => new LoadError({ message: prefix(id) }) });
}`);
  assert.match(result.failures["a.ts::f"] ?? result.fatal ?? "", /rejection mapper captures `prefix`, which can change before the mapper runs/);
});

test("Effect tryPromise rejection mapper captures that can change are refused", () => {
  const bodies = [
    [`class KeyError extends Schema.TaggedError<KeyError>()("KeyError", { key: Schema.String }) {}
export function f(id: string): Effect.Effect<number, KeyError> {
  let key = id;
  const pending = Effect.tryPromise({ try: () => getCount(id), catch: u => new KeyError({ key }) });
  key = "changed";
  return pending;
}`, /captures `key`/],
    [`let key = "global";
export function f(id: string): Effect.Effect<number, LoadError> {
  return Effect.tryPromise({ try: () => getCount(id), catch: u => new LoadError({ message: key }) });
}`, /captures `key`/],
    [`export function f(id: string): Effect.Effect<number, LoadError> {
  const box = { message: id };
  const pending = Effect.tryPromise({ try: () => getCount(id), catch: u => new LoadError({ message: box.message }) });
  box.message = "changed";
  return pending;
}`, /captures `box`/],
  ];
  for (const [body, pattern] of bodies) {
    const { result } = effectPromiseProject(body);
    const reason = result.failures["a.ts::f"] ?? result.fatal;
    assert.ok(reason, `accepted:\n${body}`);
    assert.match(reason, /rejection mapper captures .*can change before the mapper runs/);
    assert.match(reason, pattern);
  }
});

test("Effect tryPromise rejection mapper references cannot reach mutable state transitively", () => {
  const bodies = [
    [`let suffix = "initial";
export function setSuffix(next: string): void { suffix = next; }
function prefix(id: string): string { return id + suffix; }
export function f(id: string): Effect.Effect<number, LoadError> {
  return Effect.tryPromise({ try: () => getCount(id), catch: u => new LoadError({ message: prefix(id) }) });
}`, /captures `prefix`/],
    [`const state = { suffix: "initial" };
function leaf(id: string): string { return id + state.suffix; }
function prefix(id: string): string { return leaf(id); }
export function f(id: string): Effect.Effect<number, LoadError> {
  return Effect.tryPromise({ try: () => getCount(id), catch: u => new LoadError({ message: prefix(id) }) });
}`, /captures `prefix`/],
    [`const state = { suffix: "initial" };
function prefix(id: string): string { return id + state.suffix; }
const alias = prefix;
export function f(id: string): Effect.Effect<number, LoadError> {
  return Effect.tryPromise({ try: () => getCount(id), catch: u => new LoadError({ message: alias(id) }) });
}`, /captures `alias`/],
    [`function a(id: string): string { return b(id); }
function b(id: string): string { return a(id); }
export function f(id: string): Effect.Effect<number, LoadError> {
  return Effect.tryPromise({ try: () => getCount(id), catch: u => new LoadError({ message: a(id) }) });
}`, /captures `a`/],
    [`class StaticPrefix {
  static suffix = "initial";
  static prefix(id: string): string { return id + StaticPrefix.suffix; }
}
function prefix(id: string): string { return StaticPrefix.prefix(id); }
export function f(id: string): Effect.Effect<number, LoadError> {
  return Effect.tryPromise({ try: () => getCount(id), catch: u => new LoadError({ message: prefix(id) }) });
}`, /captures `prefix`/],
    [`class CustomError extends Schema.TaggedError<CustomError>()("CustomError", { message: Schema.String }) {
  constructor(args: { message: string }) { super(args); }
}
export function f(id: string): Effect.Effect<number, CustomError> {
  return Effect.tryPromise({ try: () => getCount(id), catch: u => new CustomError({ message: id }) });
}`, /captures `CustomError`/],
    [`let suffix = "initial";
function prefix(id: string): string;
function prefix(id: string): string { return id + suffix; }
export function f(id: string): Effect.Effect<number, LoadError> {
  return Effect.tryPromise({ try: () => getCount(id), catch: u => new LoadError({ message: prefix(id) }) });
}`, /captures `prefix`/],
    [`let suffix = "initial";
function prefix(id: string): string { return id + suffix; }
class CustomError extends Schema.TaggedError<CustomError>()("CustomError", { message: Schema.String, path: Schema.String }) {
  override get message(): string { return prefix(this.path); }
}
export function f(id: string): Effect.Effect<number, CustomError> {
  return Effect.tryPromise({ try: () => getCount(id), catch: u => new CustomError({ message: "bad", path: id }) });
}`, /captures `CustomError`/],
  ];
  for (const [body, pattern] of bodies) {
    const { result } = effectPromiseProject(body);
    const reason = result.failures["a.ts::f"] ?? result.fatal;
    assert.ok(reason, `accepted:\n${body}`);
    assert.match(reason, /rejection mapper captures .*can change before the mapper runs/);
    assert.match(reason, pattern);
  }
});

test("Effect tryPromise rejection mappers accept stable captures and references", () => {
  for (const body of [
    `export function f(id: string): Effect.Effect<number, LoadError> {
  const key = id;
  return Effect.tryPromise({ try: () => getCount(id), catch: u => new LoadError({ message: key }) });
}`,
    `const key = "global";
export function f(id: string): Effect.Effect<number, LoadError> {
  return Effect.tryPromise({ try: () => getCount(id), catch: u => new LoadError({ message: key }) });
}`,
    `function prefix(id: string): string { return id; }
export function f(id: string): Effect.Effect<number, LoadError> {
  return Effect.tryPromise({ try: () => getCount(id), catch: u => new LoadError({ message: prefix(id) }) });
}`,
    `function leaf(id: string): string { return id; }
function prefix(id: string): string { return leaf(id); }
export function f(id: string): Effect.Effect<number, LoadError> {
  return Effect.tryPromise({ try: () => getCount(id), catch: u => new LoadError({ message: prefix(id) }) });
}`,
    `function prefix(id: string): string;
function prefix(id: string): string { return id; }
export function f(id: string): Effect.Effect<number, LoadError> {
  return Effect.tryPromise({ try: () => getCount(id), catch: u => new LoadError({ message: prefix(id) }) });
}`,
    `const suffix = "stable";
function prefix(id: string): string { return id + suffix; }
export function f(id: string): Effect.Effect<number, LoadError> {
  return Effect.tryPromise({ try: () => getCount(id), catch: u => new LoadError({ message: prefix(id) }) });
}`,
    `function prefix(id: string): string { return id; }
const alias = prefix;
export function f(id: string): Effect.Effect<number, LoadError> {
  return Effect.tryPromise({ try: () => getCount(id), catch: u => new LoadError({ message: alias(id) }) });
}`,
    `const E = LoadError;
export function f(id: string): Effect.Effect<number, LoadError> {
  return Effect.tryPromise({ try: () => getCount(id), catch: u => new E({ message: id }) });
}`,
    `export function f(id: string): Effect.Effect<number, LoadError> {
  const box = { message: id };
  const message = box.message;
  const pending = Effect.tryPromise({ try: () => getCount(id), catch: u => new LoadError({ message }) });
  box.message = "changed";
  return pending;
}`,
    `export function f(id: string): Effect.Effect<number, LoadError> {
  let key = id;
  const pending = Effect.tryPromise({ try: () => getCount(id), catch: u => { const key = "local"; return new LoadError({ message: key }); } });
  key = "changed";
  return pending;
}`,
    `export function f(id: string): Effect.Effect<number, LoadError> {
  let key = id;
  key = "changed before";
  if (id.length > 0) {
    const key = "shadow";
    return Effect.tryPromise({ try: () => getCount(id), catch: u => new LoadError({ message: key }) });
  }
  throw new Error("empty");
}`,
    `export function f(id: string): Effect.Effect<number, LoadError> {
  let key = id;
  const pending = Effect.tryPromise({ try: () => getCount(id), catch: key => new LoadError({ message: key instanceof Error ? key.message : "bad" }) });
  key = "changed";
  return pending;
}`,
  ]) {
    const { result } = effectPromiseProject(body);
    assert.deepEqual(result.failures, {}, body);
    assert.deepEqual(result.effects["a.ts::f"], ["getCount"]);
  }
});

test("Effect tryPromise mapper helper references are checked across project modules", () => {
  const run = (helperSource, extra = "") => {
    const root = join(dir, `p${count++}`);
    mkdirSync(root);
    writeFileSync(join(root, "package.json"), `{"type":"module","dependencies":{"effect":"4.1.5"}}\n`);
    writeFileSync(join(root, "world.ts"), `export async function getCount(id: string): Promise<number> { return id.length; }\n`);
    writeFileSync(join(root, "helper.ts"), helperSource);
    writeFileSync(join(root, "a.ts"), `import { Effect, Schema } from "effect";\nimport { getCount } from "./world";\nimport { prefix } from "./helper";\nclass LoadError extends Schema.TaggedError<LoadError>()("LoadError", { message: Schema.String }) {}\n${extra}\nexport function f(id: string): Effect.Effect<number, LoadError> {\n  return Effect.tryPromise({ try: () => getCount(id), catch: u => new LoadError({ message: prefix(id) }) });\n}\n`);
    symlinkSync(join(dirname(fileURLToPath(import.meta.url)), "node_modules"), join(root, "node_modules"), "dir");
    const effects = [{ id: "getCount", call: "world.ts::getCount", signature: "(id: string): Promise<number>", kind: "read" }];
    return translate({ root, module: "M", targets: ["a.ts::f"], requireTypes: true, effects });
  };
  const stable = run(`export function prefix(id: string): string { return id; }\n`);
  assert.deepEqual(stable.failures, {});
  const mutable = run(`let suffix = "initial";\nexport function setSuffix(next: string): void { suffix = next; }\nexport function prefix(id: string): string { return id + suffix; }\n`);
  assert.match(mutable.failures["a.ts::f"] ?? mutable.fatal ?? "", /rejection mapper captures `prefix`, which can change before the mapper runs/);
  for (const write of [
    `alias.suffix = "changed";`,
    `Object.assign(alias, { suffix: "changed" });`,
    `delete alias.suffix;`,
  ]) {
    const objectMutated = run(`export function prefix(id: string): string { return id; }\n`,
      `export function mutatePrefix(): void { const alias = prefix as any; ${write} }`);
    assert.match(objectMutated.failures["a.ts::f"] ?? objectMutated.fatal ?? "", /rejection mapper captures `prefix`, which can change before the mapper runs/);
  }
});

test("stable helper DAGs are memoized instead of rewalked exponentially", () => {
  const levels = 24;
  const lines = [
    `function leaf(id: string): string { return id; }`,
    `function h0a(id: string): string { return leaf(id); }`,
    `function h0b(id: string): string { return leaf(id); }`,
  ];
  for (let level = 1; level <= levels; level += 1) {
    lines.push(`function h${level}a(id: string): string { return h${level - 1}a(id) + h${level - 1}b(id); }`);
    lines.push(`function h${level}b(id: string): string { return h${level - 1}a(id) + h${level - 1}b(id); }`);
  }
  lines.push(`function prefix(id: string): string { return h${levels}a(id) + h${levels}b(id); }`);
  const { result } = effectPromiseProject(`${lines.join("\n")}
export function f(id: string): Effect.Effect<number, LoadError> {
  return Effect.tryPromise({ try: () => getCount(id), catch: u => new LoadError({ message: prefix(id) }) });
}`);
  assert.deepEqual(result.failures, {});
});

test("Effect promise operation receiver aliases that are rewritten are refused", () => {
  const { result } = effectPromiseMethodProject(`export function f(file: OpenMediaFile, replacement: FileHandle): Effect.Effect<Stats> {
  let handle = file.handle;
  const pending = Effect.promise(() => handle.stat({ bigint: true }));
  handle = replacement;
  return pending;
}`);
  const reason = result.failures["a.ts::f"] ?? result.fatal;
  assert.ok(reason, "accepted a rewritten receiver alias");
  assert.match(reason, /captures `handle`, which can change before the promise runs/);
});

test("an opaque wrapper still does not make a nested receiver capture stable", () => {
  const { result } = effectPromiseMethodProject(`export function f(file: OpenMediaFile): Effect.Effect<Stats> {
  return Effect.promise(() => file.handle.stat({ bigint: true }));
}`, "f", " close(): void;");
  const reason = result.failures["a.ts::f"] ?? result.fatal;
  assert.ok(reason, "accepted a mutable wrapper only because it was opaque");
  assert.match(reason, /captures `file`, which can change before the promise runs|values of class and library types are opaque handles/);
});

test("Effect promise operation captures accept stable parameters and const aliases", () => {
  for (const body of [
    `export function f(id: string): Effect.Effect<number> {
  let changing = id;
  const key = changing + "-stable";
  changing = "after the copy";
  return Effect.promise(() => getCount(key));
}`,
    `type Id = string;
export function f(id: string): Effect.Effect<number> {
  return Effect.promise(() => getCount(id as Id));
}`,
  ]) {
    const { result } = effectPromiseProject(body);
    assert.deepEqual(result.failures, {}, body);
    assert.deepEqual(result.effects["a.ts::f"], ["getCount"]);
  }
});

test("Effect promise operation arguments that can throw before invocation are refused", () => {
  const bodies = [
    [`export function key(id: string): string { if (id === "") throw new Error("empty"); return id; }
export function f(id: string): Effect.Effect<number, LoadError> {
  return Effect.tryPromise({ try: () => getCount(key(id)), catch: u => new LoadError({ message: "bad" }) });
}`, /receiver and arguments must be pure values/],
    [`export function f(id: string): Effect.Effect<number, LoadError> {
  return Effect.tryPromise({ try: () => getCount(id[0].toUpperCase()), catch: u => new LoadError({ message: "bad" }) });
}`, /receiver and arguments must be pure values/],
    [`export function f(id: string): Effect.Effect<number> {
  return Effect.promise(() => getCount(id.length === 0 ? id : id));
}`, /receiver and arguments must be pure values/],
  ];
  for (const [body, pattern] of bodies) {
    const { result } = effectPromiseProject(body);
    const reason = result.failures["a.ts::f"] ?? result.fatal;
    assert.ok(reason, `accepted:\n${body}`);
    assert.match(reason, pattern);
  }
});

test("the pinned upstream statMediaFile shape needs an explicit opaque receiver", () => {
  const root = join(dir, `p${count++}`);
  mkdirSync(root);
  writeFileSync(join(root, "package.json"), `{"type":"module"}\n`);
  writeFileSync(join(root, "world.ts"), `export interface Stats { size: bigint }\nexport interface StatOptions { bigint: true }\nexport interface FileHandle { stat(options: StatOptions): Promise<Stats> }\nexport interface OpenMediaFile { readonly handle: FileHandle }\n`);
  const errorClass = `class MediaFileStatError extends Schema.TaggedError<MediaFileStatError>()("MediaFileStatError", { path: Schema.String, cause: Schema.Defect() }) {
  override get message(): string {
    return \`Failed to read metadata for media file '\${this.path}'.\`;
  }
}`;
  writeFileSync(join(root, "a.ts"), `import { Effect, Schema } from "effect";\nimport type { OpenMediaFile } from "./world";\n${errorClass}\nexport const statMediaFile = Effect.fn("statMediaFile")(function* (filePath: string, file: OpenMediaFile) {\n  return yield* Effect.tryPromise({\n    try: () => file.handle.stat({ bigint: true }),\n    catch: cause => new MediaFileStatError({ path: filePath, cause }),\n  });\n});\n`);
  symlinkSync(join(dirname(fileURLToPath(import.meta.url)), "node_modules"), join(root, "node_modules"), "dir");
  const effects = [{ id: "stat", method: "FileHandle#stat", signature: "(options: StatOptions): Promise<Stats>", kind: "read" }];
  const wrapper = translate({ root, module: "M", targets: ["a.ts::statMediaFile"], requireTypes: true, effects });
  assert.match(wrapper.failures["a.ts::statMediaFile"] ?? wrapper.fatal ?? "", /captures `file`, which can change before the promise runs/);
  assert.match(wrapper.failures["a.ts::statMediaFile"] ?? "", /object data whose contents can change outside the model/);

  writeFileSync(join(root, "a.ts"), `import { Effect, Schema } from "effect";\nimport type { FileHandle } from "./world";\n${errorClass}\nexport const statMediaFile = Effect.fn("statMediaFile")(function* (filePath: string, handle: FileHandle) {\n  return yield* Effect.tryPromise({\n    try: () => handle.stat({ bigint: true }),\n    catch: cause => new MediaFileStatError({ path: filePath, cause }),\n  });\n});\n`);
  const result = translate({ root, module: "M", targets: ["a.ts::statMediaFile"], requireTypes: true, effects });
  assert.deepEqual(result.failures, {});
  assert.match(result.source, /cause : Js\.Exn/);
  assert.match(result.source, /Proofci\.Effects\.call \.stat \(handle, \(\{ bigint := true \}/);
  assert.match(result.source, /filePath, e_cause/);
  assert.deepEqual(result.effects["a.ts::statMediaFile"], ["stat"]);
});

test("a Schema.Defect field cannot smuggle an unmodelled thrown payload", () => {
  const { result } = effectPromiseProject(`class E extends Schema.TaggedError<E>()("E", { cause: Schema.Defect() }) {}
export function f(): Effect.Effect<number, E> {
  return Effect.tryPromise({ try: () => getCount("x"), catch: u => new E({ cause: { name: "Error", message: "replacement" } }) });
}`);
  assert.match(result.failures["a.ts::f"] ?? result.fatal ?? "", /Schema\.Defect.*caught `Error`/);
});

test("unmodelled Effect promise callback shapes, concurrency and interruption are refused", () => {
  const cases = [
    [`export function f(id: string): Effect.Effect<number> { return Effect.promise(() => Promise.resolve(id.length)); }`, /only wraps a call listed under `effects`/],
    [`export function f(id: string): Effect.Effect<number> { return Effect.promise((signal) => getCount(id)); }`, /AbortSignal.*interruption/],
    [`export function f(id: string): Effect.Effect<number> { return Effect.promise(() => { const n = id.length; return getCount(id); }); }`, /exactly one declared `effects` call/],
    [`export function f(id: string): Effect.Effect<number[]> { return Effect.promise(() => Promise.all([getCount(id)])); }`, /only wraps a call listed under `effects`/],
    [`export function f(id: string): Effect.Effect<number, LoadError> { return Effect.tryPromise(() => getCount(id)); }`, /UnknownError/],
  ];
  for (const [body, pattern] of cases) {
    const { result } = effectPromiseProject(body);
    const reason = result.failures["a.ts::f"] ?? result.fatal;
    assert.ok(reason, `accepted:\n${body}`);
    assert.match(reason, pattern);
  }
});

test("the pinned Effect runtime comparison covers success, typed failure, history and promise defects", async () => {
  const root = join(dir, `p${count++}`);
  mkdirSync(root);
  writeFileSync(join(root, "package.json"), `{"type":"module","dependencies":{"effect":"4.1.5"}}\n`);
  writeFileSync(join(root, "world.ts"), `export async function getCount(id: string): Promise<number> { throw new Error("outside"); }\n`);
  writeFileSync(join(root, "a.ts"), `import { Effect, Schema } from "effect";\nimport { getCount } from "./world";\nclass LoadError extends Schema.TaggedError<LoadError>()("LoadError", { message: Schema.String }) {}\nexport function f(id: string): Effect.Effect<number, LoadError> {\n  return Effect.gen(function* () {\n    const n = yield* Effect.tryPromise({ try: () => getCount(id), catch: u => new LoadError({ message: u instanceof Error ? u.message : "bad" }) });\n    return n + 1;\n  });\n}\nexport function g(id: string): Effect.Effect<number> { return Effect.promise(() => getCount(id)); }\n`);
  symlinkSync(join(dirname(fileURLToPath(import.meta.url)), "node_modules"), join(root, "node_modules"), "dir");
  const policy = [{ id: "getCount", call: "world.ts::getCount", signature: "(id: string): Promise<number>", kind: "read" }];
  const result = translate({ root, module: "M", targets: ["a.ts::f", "a.ts::g"], requireTypes: true, effects: policy });
  assert.deepEqual(result.failures, {});
  const out = join(root, "diff");
  mkdirSync(out);
  const { skipped } = await differential({ root, out, module: "M", signatures: result.signatures, files: result.files,
    imports: result.imports, effects: result.effectList, effectsUsed: result.effects, cases: 40 });
  assert.deepEqual(skipped, []);
  const lean = readFileSync(join(out, "Differential.lean"), "utf8");
  assert.ok((lean.match(/ProofciDifferential\.agreeAsync/g) ?? []).length > 0, lean);
  assert.ok((lean.match(/ProofciDifferential\.agreeDefectAsync/g) ?? []).length >= 2, `defect cases missing`);
  assert.match(lean, /Js\.Settled\.failed \(Proofci\.Effects\.Failure\.LoadError/);
  assert.match(lean, /match e0 with \| ⟨Proofci\.Effects\.Op\.getCount, a, _⟩/);
});

// The `ts-effect` example's `ReplayStore` service, its tag class kept private unless `exported`.
function serviceProject(exported = false) {
  const example = join(dirname(fileURLToPath(import.meta.url)), "../examples/ts-effect");
  const root = join(dir, `p${count++}`);
  mkdirSync(join(root, "src"), { recursive: true });
  for (const f of ["package.json", "tsconfig.json", "src/contracts.ts"])
    writeFileSync(join(root, f), readFileSync(join(example, f), "utf8"));
  const store = readFileSync(join(example, "src/replayStore.ts"), "utf8");
  assert.match(store, /^export class ReplayStore /m);
  writeFileSync(join(root, "src/replayStore.ts"), exported ? store : store.replace(/^export class ReplayStore /m, "class ReplayStore "));
  symlinkSync(join(dirname(fileURLToPath(import.meta.url)), "node_modules"), join(root, "node_modules"), "dir");
  const effects = [
    { id: "replayStore", service: "src/replayStore.ts::ReplayStore", kind: "read" },
    { id: "replayStoreSeen", method: "ReplayStore#seen", signature: "(jti: string): Effect<boolean, OrchestratorMcpFailure>", kind: "read" },
    { id: "replayStoreRecord", method: "ReplayStore#record", signature: "(jti: string): Effect<void, OrchestratorMcpFailure>", kind: "write" },
  ];
  const result = translate({ root, module: "M", targets: ["src/replayStore.ts::consumeProofJti"], requireTypes: true, effects });
  assert.deepEqual(result.failures, {});
  return { root, result };
}

test("a private `service:` tag is exposed to the Node run, which provides its stand-in", async () => {
  const replayOf = async exported => {
    const { root, result } = serviceProject(exported);
    assert.deepEqual(result.serviceList.map(s => s.service), ["src/replayStore.ts::ReplayStore"]);
    const out = join(root, "diff");
    mkdirSync(out);
    const { skipped } = await differential({ root, out, module: "M", signatures: result.signatures, files: result.files,
      imports: result.imports, effects: result.effectList, services: result.serviceList, effectsUsed: result.effects, cases: 8 });
    assert.deepEqual(skipped, []);
    return readFileSync(join(out, "Differential.lean"), "utf8");
  };
  const replay = await replayOf(false);
  // Every case asked the stand-in: without it the run dies at `yield* ReplayStore`.
  assert.equal((replay.match(/#eval ProofciDifferential\.agree\w*Async "\d+" .*Op\.replayStoreSeen/g) ?? []).length, 6, replay);
  // The same cases, settled the same way, as with the tag exported.
  assert.equal(replay, await replayOf(true));
});

test("a `service:` tag the run can't load skips the target instead of running it without the service", async () => {
  const { root, result } = serviceProject();
  const out = join(root, "diff");
  mkdirSync(out);
  const services = result.serviceList.map(s => ({ ...s, service: "src/replayStore.ts::NoSuchTag", tag: "NoSuchTag" }));
  const { skipped } = await differential({ root, out, module: "M", signatures: result.signatures, files: result.files,
    imports: result.imports, effects: result.effectList, services, effectsUsed: result.effects, cases: 8 });
  assert.equal(skipped.length, 1);
  assert.match(skipped[0], /consumeProofJti: the `service:` tag `src\/replayStore\.ts::NoSuchTag` could not be loaded/);
  assert.doesNotMatch(readFileSync(join(out, "Differential.lean"), "utf8"), /#eval ProofciDifferential\.agree/);
});

test("tuple `.length` still evaluates its receiver expression", () => {
  const source = `
    function makePair(n: number): readonly [number, number] {
      if (n < 0) throw new Error("neg");
      return [n, n + 1];
    }
    export function f(n: number): number {
      return makePair(n).length;
    }
  `;
  const result = run(source);
  assert.deepEqual(result.failures, {});
  assert.match(result.source, /makePair n/);
});

test("`for (; test; update)` carries a counter declared before the loop, and the code after sees it", () => {
  const { failures, source } = run(`export function f(s: string): number {
  let i = 0;
  let spaces = 0;
  for (; i < s.length; i++) {
    if (s.charCodeAt(i) === 32) { spaces++; continue; }
    if (s.charCodeAt(i) === 46) break;
  }
  return i * 100 + spaces;
}`);
  assert.deepEqual(failures, {});
  // The counter is loop state and the loop's result: one tuple goes in and out.
  assert.match(source, /\) \(i, spaces\) : Result \(Js\.Num × Js\.Num\)\)/);
  // `continue` still runs the update before the next turn.
  assert.ok((source.match(/Js\.add i_\w+ \(Js\.lit \(1\)\)/g) ?? []).length >= 2, source);
  assert.match(failure(`export function f(n: number): number { let i = 0; for (i = 0; i < n; i++) {} return i; }`), /a `for` loop needs a declaration/);
  assert.match(failure(`export function f(n: number): number { let i = 0; for (; i < n;) { i++; } return i; }`), /a `for` loop needs a condition and an update/);
});

test("a numeric `enum` member is the constant the compiler gives it, across files and aliases", () => {
  const { failures, source } = run(`import { Chain as C } from "./chains";
export function f(c: C, n: number): number { return c === C.Base ? n + C.Base : C.Mainnet; }`,
  { "chains.ts": `export enum Chain { Mainnet = 1, Base = 8453, Next }` });
  assert.deepEqual(failures, {});
  assert.match(source, /\(c : Js\.Num\) \(n : Js\.Num\)/);
  assert.match(source, /Js\.lit \(8453\)/);
  assert.match(source, /Js\.lit \(1\)/);
  // An implicit member counts on from the one before.
  assert.match(run(`enum E { A = 7, B } export function f(): number { return E.B; }`).source, /Js\.lit \(8\)/);
  assert.match(failure(`enum E { A = "a" } export function f(): string { return E.A; }`), /string `enum` members are not supported/);
  assert.match(failure(`enum E { A = "ab".length } export function f(): number { return E.A; }`), /whose value is computed/);
  assert.match(failure(`enum E { A } export function f(): number { const e = E; return e.A; }`), /only supported through its members/);
  assert.match(failure(`declare enum E { A = 1 } export function f(): number { return E.A; }`), /declared with `declare`/);
});

test("a `purry` dispatch with type-only overload variants models the one whose types are the implementation's", () => {
  const internal = file => readFileSync(new URL(`../examples/ts-remeda/src/internal/${file}`, import.meta.url), "utf8");
  const files = { "internal/purryByArity.ts": internal("purryByArity.ts"), "internal/dataLastImplementation.ts": internal("dataLastImplementation.ts") };
  const add = `import { purry2 } from "./internal/purryByArity";
export function add(value: bigint, addend: bigint): bigint;
export function add(value: number, addend: number): number;
export function add(addend: bigint): (value: bigint) => bigint;
export function add(addend: number): (value: number) => number;
export function add(valueOrAddend: bigint | number, addend?: bigint | number): unknown {
  return purry2(addImplementation, arguments.length, valueOrAddend, addend);
}
const addImplementation = (value: number, addend: number): number => value + addend;
`;
  const first = run(add, files, "add");
  assert.deepEqual(first.failures, {});
  assert.match(first.source, /def a\.add \(value : Js\.Num\) \(addend : Js\.Num\) : Result Js\.Num/);
  assert.match(first.source, /def a\.add\.last \(addend : Js\.Num\) \(value : Js\.Num\)/);
  // Calls through the modelled forms use them; a call the compiler resolves to
  // the `bigint` variant is refused instead of reaching the `number` model.
  const callers = `${add}
export function g(n: number): number { return add(n, 2) + add(3)(n); }
export function h(n: bigint): bigint { return add(n, 2n); }
export function k(n: bigint): bigint { return add(2n)(n); }`;
  assert.deepEqual(run(callers, files, "g").failures, {});
  assert.match(failure(callers, files, "h"), /resolves to an overload of `add` whose types aren't its implementation's/);
  assert.match(failure(callers, files, "k"), /resolves to an overload of `add` whose types aren't its implementation's/);
  // Two variants that both match, or none that does, still pick no call form.
  const none = add.replace("const addImplementation = (value: number, addend: number): number => value + addend;",
    "const addImplementation = (value: string, addend: string): string => value + addend;");
  assert.match(failure(none, files, "add"), /don't pick one data-first and at most one data-last call form/);
});

test("a `purryWithLazyN` dispatch is modelled like `purryN`: the `lazy` factory only reaches `pipe`", () => {
  const internal = file => readFileSync(new URL(`../examples/ts-remeda/src/internal/${file}`, import.meta.url), "utf8");
  const pinned = file => readFileSync(new URL(`./fixtures/remeda-2.62.4/internal/${file}`, import.meta.url), "utf8");
  const files = {
    "internal/purryWithLazyByArity.ts": pinned("purryWithLazyByArity.ts"),
    "internal/lazyDataLastImplementation.ts": pinned("lazyDataLastImplementation.ts"),
    "internal/dataLastImplementation.ts": internal("dataLastImplementation.ts"),
  };
  const take = `import { purryWithLazy2 } from "./internal/purryWithLazyByArity";
export function f(data: readonly number[], n: number): number[];
export function f(n: number): (data: readonly number[]) => number[];
export function f(dataOrN: readonly number[] | number, n?: number): unknown {
  return purryWithLazy2(fImpl, lazyImpl, arguments.length, dataOrN, n);
}
const fImpl = (data: readonly number[], n: number): number[] => n > 0 ? data.slice(0, n) : [];
function lazyImpl(n: number): (item: number) => number { return item => item + n; }
`;
  const out = run(take, files, "f");
  assert.deepEqual(out.failures, {});
  assert.match(out.source, /def a\.f \(data : \(List Js\.Num\)\) \(n : Js\.Num\)/);
  assert.match(out.source, /def a\.f\.last \(n : Js\.Num\) \(data : \(List Js\.Num\)\) : Result \(List Js\.Num\) := a\.f data n/);
  // The lazy factory is never translated: only `pipe` reads it.
  assert.doesNotMatch(out.source, /lazyImpl/);
  // Callers use both call forms.
  const callers = `${take}
export function g(xs: readonly number[]): number[] { return f(1)(f(xs, 3)); }`;
  const called = run(callers, files, "g");
  assert.deepEqual(called.failures, {});
  assert.match(called.source, /a\.f\.last/);
  // The `lazy` argument must be a name, so skipping it skips no effect.
  assert.match(failure(take.replace("lazyImpl, arguments.length", "makeLazy(), arguments.length") + "function makeLazy(): (n: number) => (item: number) => number { return lazyImpl; }\n", files, "f"),
    /is only modelled when its `lazy` argument is a name/);
  assert.match(failure(take.replace("lazyImpl, arguments.length, dataOrN", "lazyImpl, 2, dataOrN"), files, "f"),
    /is only modelled when its third argument is `arguments.length`/);
  // A look-alike helper file is refused, not trusted.
  const fake = { ...files, "internal/purryWithLazyByArity.ts": pinned("purryWithLazyByArity.ts").replace("argumentsLength >= 2", "argumentsLength >= 1") };
  assert.match(failure(take, fake, "f"), /look-alike/);
});

test("an `unknown` parameter is read only by type tests, which see its `typeof` and built-in classes", () => {
  emits(`export function f(v: unknown): boolean { return typeof v === "string"; }`,
    "(v : Js.Unknown)", `Js.Unknown.typeOf v = (js!"string")`);
  emits(`export function f(v: unknown): boolean { return v !== null && typeof v === "object"; }`,
    "¬(Js.Unknown.isNull v = true)", `Js.Unknown.typeOf v = (js!"object")`);
  emits(`export function f(v: unknown): boolean { return v instanceof globalThis.Uint16Array; }`, `Js.Unknown.instOf v "Uint16Array" = true`);
  emits(`export function f(v: unknown): boolean { return v instanceof Date; }`, `Js.Unknown.instOf v "Date" = true`);
  emits(`export function f(v: unknown): boolean { return v == null; }`, "Js.Unknown.isNullish v = true");
  emits(`export function f(v: unknown): number { if (v === undefined) return 1; if (typeof v !== "function") return 2; return 3; }`,
    "Js.Unknown.isUndef v = true", `¬(Js.Unknown.typeOf v = (js!"function"))`);
  // Passed on to another `unknown` parameter as it is.
  emits(`function g(w: unknown): boolean { return w === null; }
export function f(v: unknown): boolean { return g(v); }`, "_root_.a.g v");
  // Everything else needs the payload the model drops.
  rejects(`export function f(v: unknown): number { return typeof v === "string" ? v.length : 0; }`, /an `unknown` value is only read by/);
  rejects(`export function f(v: unknown, w: unknown): boolean { return v === w; }`, /only compared with `null` or `undefined`/);
  rejects(`export function f(v: unknown): boolean { return v === 1; }`, /only compared with `null` or `undefined`/);
  rejects(`export function f(v: unknown): boolean { return typeof v == "string"; }`, /`typeof` on an `unknown` value is only supported compared with `===`/);
  rejects(`class K {}\nexport function f(v: unknown): boolean { return v instanceof K; }`, /only supported with a built-in class/);
  rejects(`const Date = class {};\nexport function f(v: unknown): boolean { return v instanceof Date; }`, /only supported with a built-in class/);
  rejects(`export function f(v: unknown): unknown { return null; }`, /only supported as the type of a function's own parameter/);
  rejects(`export function f(v: unknown[]): boolean { return v.length > 0; }`, /only supported as the type of a function's own parameter/);
  rejects(`export function f(v?: unknown): boolean { return v === undefined; }`, /optional or defaulted `unknown` parameter/);
  rejects(`function g(w: unknown): boolean { return w === null; }
export function f(v: number): boolean { return g(v); }`, /only an `unknown` parameter can be passed/);
});

function boundaryProject(body, { effects = [], target = "f", schemas = "" } = {}) {
  const root = join(dir, `p${count++}`);
  mkdirSync(root);
  writeFileSync(join(root, "package.json"), `{"type":"module","dependencies":{"effect":"4.1.5"}}\n`);
  writeFileSync(join(root, "a.ts"), `import { Cause, Effect, Option, Schema } from "effect";\nexport class LoadError extends Schema.TaggedError<LoadError>()("LoadError", { message: Schema.String }) {}\nconst Body = Schema.Struct({ id: Schema.String, n: Schema.Number });\n${schemas}${body}\n`);
  symlinkSync(join(dirname(fileURLToPath(import.meta.url)), "node_modules"), join(root, "node_modules"), "dir");
  return translate({ root, module: "M", targets: [`a.ts::${target}`], requireTypes: true, effects });
}

const DECODE_BODY = [{ id: "decodeBody", decode: "a.ts::Body", kind: "read" }];

test("Effect.fromNullishOr fails with the effect package's NoSuchElementError on null or undefined", () => {
  const result = boundaryProject(`export function f(n: number | undefined): Effect.Effect<number, Cause.NoSuchElementError> {
    return Effect.fromNullishOr(n);
  }`);
  assert.deepEqual(result.failures, {});
  assert.match(result.source, /match n with \| some (\w+) => Js\.Eff\.pure \1 \| none => Js\.Eff\.fail \(Proofci\.Effects\.Failure\.NoSuchElementError ⟨\(js!"NoSuchElementError"\)⟩\)/);
  assert.match(result.source, /structure Proofci\.Package\.effect\.NoSuchElementError/);
});

test("Effect.fromOption reads an effect Option value; Option.some/none/isSome translate to Lean Option", () => {
  const result = boundaryProject(`export function f(n: number): Effect.Effect<number, Cause.NoSuchElementError> {
    const o = n > 0 ? Option.some(n) : Option.none<number>();
    return Effect.fromOption(Option.isSome(o) ? o : Option.none<number>());
  }`);
  assert.deepEqual(result.failures, {});
  assert.match(result.source, /\(some n\)/);
  assert.match(result.source, /\(none : Option Js\.Num\)/);
  assert.match(result.source, /\(Option\.isSome o\)/);
  assert.match(result.source, /\| some (\w+) => Js\.Eff\.pure \1 \| none => Js\.Eff\.fail/);
});

test("an effect Option result is a Lean Option", () => {
  const result = boundaryProject(`export function f(n: number): Option.Option<number> { return n > 1 ? Option.some(n) : Option.none(); }`);
  assert.deepEqual(result.failures, {});
  assert.match(result.source, /: Option Js\.Num|Option \(?Js\.Num/);
});

test("Option forms the model can't represent are refused with a reason", () => {
  assert.match(boundaryProject(`export function f(n: number | null): Option.Option<number | null> { return Option.some(n); }`).failures["a.ts::f"],
    /can itself be `null` or `undefined`/);
  assert.match(boundaryProject(`export function f(n: number): Effect.Effect<number, Cause.NoSuchElementError> {
    return Effect.fromOption(Option.some(n), { onNone: () => 0 } as never);
  }`).failures["a.ts::f"] ?? "", /./);
});

test("yield* on an Option is refused as the effect 4 type error it is", () => {
  const result = boundaryProject(`export function f(n: number): Effect.Effect<number> {
    return Effect.gen(function* () { const v = yield* Option.some(n); return v; });
  }`);
  assert.match(result.failures["a.ts::f"], /effect 4 no longer makes them yieldable/);
});

test("Effect.fromResult stays refused: Result values are not modelled yet", () => {
  const result = boundaryProject(`import { Result } from "effect";\nexport function f(n: number): Effect.Effect<number, string> { return Effect.fromResult(Result.succeed(n)); }`);
  assert.match(result.failures["a.ts::f"], /`Result` values are not modelled yet/);
});

test("a declared Schema.decodeUnknownEffect is one settled oracle step on the world", () => {
  const result = boundaryProject(`export function f(raw: string): Effect.Effect<number, LoadError> {
    return Schema.decodeUnknownEffect(Body)(raw).pipe(Effect.map(b => b.n), Effect.mapError(e => new LoadError({ message: e._tag })));
  }`, { effects: DECODE_BODY });
  assert.deepEqual(result.failures, {});
  assert.match(result.source, /Proofci\.Effects\.callSettled \.decodeBody raw >>= Js\.Eff\.settle/);
  assert.match(result.source, /\| decodeBody -- Schema\.decode\(a\.ts Body\)/);
  assert.deepEqual(result.effects["a.ts::f"], ["decodeBody"]);
  const op = result.effectList.find(entry => entry.id === "decodeBody");
  assert.deepEqual(op.schema, { file: "a.ts", name: "Body", direction: "decode", member: "decodeUnknownEffect" });
  assert.equal(op.settled, true);
  assert.equal(op.returns.kind, "effect");
  assert.deepEqual(op.returns.errors.map(error => error.lean), ["Proofci.Package.effect.SchemaError"]);
});

test("an undeclared schema decode is an outside operation the manifest must list", () => {
  const result = boundaryProject(`export function f(raw: string): Effect.Effect<number, Schema.SchemaError> {
    return Schema.decodeUnknownEffect(Body)(raw).pipe(Effect.map(b => b.n));
  }`);
  assert.match(result.failures["a.ts::f"], /`effects` doesn't list — add a `decode: a\.ts::Body` entry/);
});

test("synchronous and non-Effect schema decoders are refused with the Effect form to use", () => {
  const sync = boundaryProject(`export function f(raw: string): number { return Schema.decodeUnknownSync(Body)(raw).n; }`, { effects: DECODE_BODY });
  assert.match(sync.failures["a.ts::f"], /throws on a bad input/);
  const exit = boundaryProject(`export function f(raw: string): Option.Option<{ readonly id: string; readonly n: number }> { return Schema.decodeUnknownOption(Body)(raw); }`, { effects: DECODE_BODY });
  assert.match(exit.failures["a.ts::f"], /returns an `Option`/);
});

test("one decode entry has one input type", () => {
  const result = boundaryProject(`export function f(raw: string, s: number): Effect.Effect<number, Schema.SchemaError> {
    return Effect.gen(function* () {
      const a = yield* Schema.decodeUnknownEffect(Body)(raw);
      const b = yield* Schema.decodeUnknownEffect(Body)(s);
      return a.n + b.n;
    });
  }`, { effects: DECODE_BODY });
  assert.match(result.failures["a.ts::f"], /one `decode:` entry has one input type/);
});

test("a `Some<A> | None<A>` union a ternary infers is one effect Option", () => {
  const result = boundaryProject(`export function f(n: number): Effect.Effect<Option.Option<number>> {
    return Effect.succeed(n).pipe(Effect.map(v => v > 0 ? Option.some(v) : Option.none<number>()));
  }`);
  assert.deepEqual(result.failures, {});
  assert.match(result.source, /Proofci\.Effects\.Eff \(Option Js\.Num\)/);
});
