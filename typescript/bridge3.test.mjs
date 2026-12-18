import assert from "node:assert/strict";
import { mkdtempSync, mkdirSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after, test } from "node:test";
import { generate } from "../spike/core/bridge3.mjs";
import { workspacePaths } from "./paths.mjs";

const dir = mkdtempSync(join(tmpdir(), "bridge3-"));
after(() => rmSync(dir, { recursive: true, force: true }));

// changesets' trimSlashes: two `while` loops and a binder (`end`) whose view name is a
// Lean keyword, so the SSA suffix `_vN` used to leak into the step rule's heap keys.
test("two loops emit one `first`-combined rule per loop kind, on real names", () => {
  const root = join(dir, "pkg");
  mkdirSync(join(root, "src"), { recursive: true });
  writeFileSync(join(root, "package.json"), `{"name":"pkg","version":"0.0.0"}`);
  writeFileSync(join(root, "src/utils.ts"), `export function trimSlashes(str: string): string {
  let start = 0;
  let end = str.length;
  while (start < end && str.charCodeAt(start) === 47) start++;
  while (end > start && str.charCodeAt(end - 1) === 47) end--;
  return str.slice(start, end);
}
`);
  const { text } = generate(root, "src/utils.ts::trimSlashes", workspacePaths(root));
  const rules = text.match(/^macro_rules \| `\(tactic\| c_while\)/gm) ?? [];
  assert.equal(rules.length, 1, text.match(/macro_rules[^\n]*/g)?.join("\n"));
  const stepWhile = text.match(/apply step_while/g) ?? [];
  assert.equal(stepWhile.length, 2, "both loops must be alternatives of the one `first`");
  assert.ok(!/"[a-zA-Z]+_v\d+"/.test(text), "a `_vN` name leaked into a heap key");
  assertBalanced(text);
});

// The emitted macro text must parse: the `first`-combined rule wraps each loop's tactic in
// parens, and each wrapper contributes its own close. (A spare `)` once closed the removed
// outer `(tactic| (` and broke every loop's bridge.)
const assertBalanced = text => {
  const at = text.indexOf("macro_rules");
  const end = text.indexOf("\ntheorem", at);
  const seg = text.slice(at, end > at ? end : undefined);
  let depth = 0;
  for (const ch of seg) {
    if (ch === "(") depth++;
    else if (ch === ")") { depth--; assert.ok(depth >= 0, "extra `)` in emitted macro text"); }
  }
  assert.equal(depth, 0, "unclosed `(` in emitted macro text");
};

test("one loop emits a balanced `first`-combined rule", () => {
  const root = join(dir, "pkg1");
  mkdirSync(join(root, "src"), { recursive: true });
  writeFileSync(join(root, "package.json"), `{"name":"pkg1","version":"0.0.0"}`);
  writeFileSync(join(root, "src/u.ts"), `export function total(xs: number[]): number {
  let s = 0;
  for (const x of xs) s += x;
  return s;
}
`);
  const { text } = generate(root, "src/u.ts::total", workspacePaths(root));
  const rules = text.match(/^macro_rules \| `\(tactic\| c_for\)/gm) ?? [];
  assert.equal(rules.length, 1, text.match(/macro_rules[^\n]*/g)?.join("\n"));
  assert.equal((text.match(/apply step_for/g) ?? []).length, 1);
  assertBalanced(text);
});

import { lower } from "../spike/core/lower.mjs";

// formbricks' raiseLowQualityFlag shape: a record returned as `{ ...f, strict: true }`, and a
// dict spread followed by its own key. Both used to fail or lower to the wrong Core primitive.
test("a spread followed by own keys lowers to a record copy plus the own fields", () => {
  const root = join(dir, "pkg2");
  mkdirSync(join(root, "src"), { recursive: true });
  writeFileSync(join(root, "package.json"), `{"name":"pkg2","version":"0.0.0"}`);
  writeFileSync(join(root, "src/flag.ts"), `type Flags = { strict: boolean; label: string };
export function raise(f: Flags): Flags { return { ...f, strict: true }; }
export function merge(d: Record<string, number>): Record<string, number> { return { ...d, n: 1 }; }
`);
  const { lean } = lower(root, ["src/flag.ts::raise", "src/flag.ts::merge"], { paths: workspacePaths(root) });
  assert.match(lean, /\.record \[\("label", \.field \((\.var "f"|«f»)\) "label"\), \("strict", \.lit \(\.bool true\)\)\]/);
  assert.match(lean, /\.recPut \[\.prim \.recCopy \[(?:\.var "d"|«d»)\], \.lit \(\.str /);
});

const writePackage = (name, files) => {
  const root = join(dir, name);
  mkdirSync(join(root, "src"), { recursive: true });
  writeFileSync(join(root, "package.json"), `{"name":${JSON.stringify(name)},"version":"0.0.0"}`);
  for (const [file, source] of Object.entries(files)) writeFileSync(join(root, "src", file), source);
  return root;
};

test("BigInt(number) and BigInt(literal) lower exactly and generate bridge theorems", () => {
  const root = writePackage("bigint-basic", { "a.ts": `export function f(a: number): bigint { return BigInt(a); }
export function lit(): bigint { return BigInt(10000); }
export function unionNum(flag: boolean): bigint { const bps = flag ? 100 : 200; return BigInt(bps); }
export function unionBig(flag: boolean): bigint { return BigInt(flag ? 1n : 2n); }
` });
  const paths = workspacePaths(root);
  const { lean } = lower(root, ["src/a.ts::f", "src/a.ts::lit", "src/a.ts::unionNum", "src/a.ts::unionBig"], { paths });
  assert.match(lean, /\.ret \(\.prim \.bigOf \[\.var "a"\]\)/);
  assert.match(lean, /\.ret \(\.prim \.bigOf \[\.lit \(\.num \(F64\.ofInt \(10000\)\)\)\]\)/);
  assert.match(lean, /\.ret \(\.prim \.bigOf \[\.var "bps"\]\)/);
  for (const target of ["src/a.ts::f", "src/a.ts::lit", "src/a.ts::unionNum"]) {
    const { text } = generate(root, target, paths);
    assert.ok(text.includes(".prim .bigOf"), target);
    assert.match(text, /theorem src_a_(f|lit|unionNum)_bridge/);
    assert.match(text, /#print axioms src_a_(f|lit|unionNum)_bridge/);
  }
  const { text: bigText } = generate(root, "src/a.ts::unionBig", paths);
  assert.ok(!bigText.includes(".prim .bigOf"), bigText);
  assert.match(bigText, /theorem src_a_unionBig_bridge/);
});

test("a shadowed BigInt is an ordinary callee, never the conversion primitive", () => {
  const root = writePackage("bigint-shadow", { "a.ts": `function BigInt(x: number): bigint { return 0n; }
export function f(a: number): bigint { return BigInt(a); }
` });
  const paths = workspacePaths(root);
  const { lean } = lower(root, ["src/a.ts::f"], { paths });
  assert.ok(!lean.includes(".prim .bigOf"), lean);
  assert.match(lean, /\.ret \(\.call "src_a_BigInt" \[\.var "a"\]\)/);
  const { text } = generate(root, "src/a.ts::f", paths);
  assert.ok(!text.includes(".prim .bigOf"), text);
  assert.ok(text.includes('.call "src_a_BigInt"'), text);
});

test("BigInt rejects values outside the exact safe-integer bridge", () => {
  const cases = [
    ["fraction", "export function f(a: number): bigint { return BigInt(a + 0.5); }", /BigInt/],
    ["double-context", "export function f(a: number): bigint { const x = a + 0.5; return BigInt(a); }", /BigInt/],
    ["nullable", "export function f(a: number | undefined): bigint { return BigInt(a); }", /non-null number or bigint/],
    ["string", "export function f(a: string): bigint { return BigInt(a); }", /non-null number or bigint/],
  ];
  for (const [name, source, pattern] of cases) {
    const root = writePackage(`bigint-bad-${name}`, { "a.ts": source });
    assert.throws(() => generate(root, "src/a.ts::f", workspacePaths(root)), pattern, name);
  }
});

test("built-in error arguments keep pure computation but reject writes and object coercion", () => {
  const root = writePackage("throw-arguments", { "a.ts": `export function direct(size: number): number { if (size <= 0) throw new RangeError("Invalid size: " + size.toString()); return size; }
export function mutate(xs: number[]): number { if (xs.length) throw new Error(xs.push(1).toString()); return 0; }
export function coerce(o: { toString(): string }): number { throw new Error(\`\${o}\`); }
` });
  const paths = workspacePaths(root);
  assert.ok(lower(root, ["src/a.ts::direct"], { paths }).lean.includes(".throw"));
  assert.throws(() => lower(root, ["src/a.ts::mutate"], { paths }), /a write inside a thrown error/);
  assert.throws(() => lower(root, ["src/a.ts::coerce"], { paths }), /non-primitive value inside a thrown error/);
});

test("an inert Error subclass throw lowers, while an observable constructor is rejected", () => {
  const root = writePackage("bigint-errors", { "a.ts": `class InertSdkError extends Error {
  readonly code: string;
  constructor(message: string, code: string) {
    super(message);
    this.name = "InertSdkError";
    this.code = code;
    Object.setPrototypeOf(this, InertSdkError.prototype);
  }
}
export function inert(a: number): bigint {
  if (a < 0) throw new InertSdkError("negative", "NEGATIVE");
  return BigInt(a);
}
class ObservedError extends Error {
  constructor(message: string) {
    super(message);
    console.log(message);
  }
}
export function observed(a: number): bigint {
  if (a < 0) throw new ObservedError("negative");
  return BigInt(a);
}
` });
  const paths = workspacePaths(root);
  const { lean } = lower(root, ["src/a.ts::inert"], { paths });
  assert.match(lean, /\.throw \(\.lit \(\.str \[69, 114, 114, 111, 114\]\)\)/);
  const { text } = generate(root, "src/a.ts::inert", paths);
  assert.ok(text.includes(".prim .bigOf"), text);
  assert.match(text, /theorem src_a_inert_bridge/);
  assert.throws(() => lower(root, ["src/a.ts::observed"], { paths }), /inert error subclass/);
});

// The Uniswap liquidity-launcher SDK shape unlocked by the typed translator: the fee
// denominator is a module-level number converted with BigInt, the custom SDK error only
// initializes its own fields, and bigint multiplication/division happens inside a loop.
test("the liquidity-launcher fee function generates a proved-status bridge artifact", () => {
  const root = writePackage("launcher-sdk", {
    "addresses.ts": `export const FEE_SPLIT_BPS_DENOMINATOR = 10000
`,
    "errors.ts": `export type LauncherErrorCode = 'INVALID_INPUT'
export class LauncherSdkError extends Error {
  readonly code: LauncherErrorCode
  constructor(code: LauncherErrorCode, message: string) {
    super(message)
    this.name = 'LauncherSdkError'
    this.code = code
    Object.setPrototypeOf(this, LauncherSdkError.prototype)
  }
}
`,
    "instantLaunchFees.ts": `import { FEE_SPLIT_BPS_DENOMINATOR } from './addresses'
import { LauncherSdkError } from './errors'
export interface FeesCollectedAmounts { nativeAmount: bigint; tokenAmount: bigint }
export interface CreatorFeeSplitBps { creatorFeeNativeBps: number; creatorFeeTokenBps: number }
export interface NativeAndTokenAmounts { native: bigint; token: bigint }
export function creatorFeesAccumulated(feesCollectedEvents: readonly FeesCollectedAmounts[], split: CreatorFeeSplitBps): NativeAndTokenAmounts {
  const nativeBps = toBps(split.creatorFeeNativeBps, 'creatorFeeNativeBps')
  const tokenBps = toBps(split.creatorFeeTokenBps, 'creatorFeeTokenBps')
  let native = 0n
  let token = 0n
  for (const event of feesCollectedEvents) {
    requireNonNegative(event.nativeAmount, 'nativeAmount')
    requireNonNegative(event.tokenAmount, 'tokenAmount')
    native += (event.nativeAmount * nativeBps) / BigInt(FEE_SPLIT_BPS_DENOMINATOR)
    token += (event.tokenAmount * tokenBps) / BigInt(FEE_SPLIT_BPS_DENOMINATOR)
  }
  return { native, token }
}
function toBps(bps: number, name: string): bigint {
  if (!Number.isInteger(bps) || bps < 0 || bps > FEE_SPLIT_BPS_DENOMINATOR) {
    throw new LauncherSdkError('INVALID_INPUT', \`${"$"}{name} must be an integer between 0 and \${FEE_SPLIT_BPS_DENOMINATOR}\`)
  }
  return BigInt(bps)
}
function requireNonNegative(amount: bigint, name: string): void {
  if (amount < 0n) throw new LauncherSdkError('INVALID_INPUT', \`${"$"}{name} must not be negative\`)
}
` });
  const { text } = generate(root, "src/instantLaunchFees.ts::creatorFeesAccumulated", workspacePaths(root));
  assert.equal((text.match(/\.prim \.bigOf/g) ?? []).length, 3, text);
  assert.match(text, /theorem src_instantLaunchFees_creatorFeesAccumulated_bridge/);
  assert.match(text, /theorem src_instantLaunchFees_toBps_bridge/);
  assert.match(text, /theorem src_instantLaunchFees_requireNonNegative_bridge/);
  assert.match(text, /#print axioms src_instantLaunchFees_creatorFeesAccumulated_bridge/);
});
