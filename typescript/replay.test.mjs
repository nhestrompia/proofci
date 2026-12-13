import { after, test } from "node:test";
import assert from "node:assert/strict";
import { mkdtempSync, mkdirSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { Effect, Cause } from "effect";
import { decodeValue, encodeValue, equivalence, runAsync } from "./differential.mjs";

const root = mkdtempSync(join(tmpdir(), "proofci-replay-"));
after(() => rmSync(root, { recursive: true, force: true }));
let projects = 0;
const project = files => {
  const dir = join(root, `p${projects++}`);
  for (const [path, text] of Object.entries(files)) {
    mkdirSync(join(dir, path.split("/").slice(0, -1).join("/")), { recursive: true });
    writeFileSync(join(dir, path), text);
  }
  return dir;
};
const signature = { "a.ts::f": { file: "a.ts", name: "f", params: [{ kind: "number" }], result: { kind: "number" }, exported: true, async: false } };
const changed = () => {
  const base = project({ "a.ts": "export function f(x: number): number { return x > 0 ? x : 0; }\n" });
  const head = project({ "a.ts": "export function f(x: number): number { return x > 0 ? x : 1; }\n" });
  return { base, head };
};
const run = (head, base, replay = null) => equivalence({
  root: head, base, out: join(head, `eq${replay ? "-replay" : ""}`), signatures: signature,
  files: ["a.ts"], imports: {}, cases: 30, broad: false, replay,
});

test("exact values survive the report encoding", () => {
  const values = [undefined, 0n, -0, NaN, Infinity, 2 ** 60, 1.7976931348623157e308,
    new Map([["a", new Set([1, 2])]]), { x: undefined, y: [1n] }];
  for (const value of values) {
    const copy = decodeValue(encodeValue(value));
    if (value instanceof Map) {
      assert.ok(copy instanceof Map);
      assert.deepEqual([...copy.keys()], ["a"]);
      assert.deepEqual([...copy.get("a")], [1, 2]);
    } else if (typeof value === "object" && value !== null) {
      assert.equal("x" in copy, true);
      assert.equal(copy.x, undefined);
      assert.equal(copy.y[0], 1n);
    } else if (typeof value === "number" && Object.is(value, -0)) assert.equal(Object.is(copy, -0), true);
    else if (typeof value === "number" && Number.isNaN(value)) assert.equal(Number.isNaN(copy), true);
    else assert.equal(copy, value);
  }
});

test("encoded Error values keep their observable name and message through cloning", () => {
  for (const ErrorConstructor of [Error, TypeError, RangeError]) {
    const encoded = encodeValue(new ErrorConstructor("boom"));
    assert.deepEqual(encoded, {
      __proofciValue: "error",
      value: [ErrorConstructor.name, "boom"],
    });
    const copy = decodeValue(encoded);
    const clone = structuredClone(copy);
    assert.equal(copy.name, ErrorConstructor.name);
    assert.equal(copy.message, "boom");
    assert.equal(clone.name, ErrorConstructor.name);
    assert.equal(clone.message, "boom");
    assert.ok(clone instanceof ErrorConstructor);
  }
});

test("encoded Error decoding is inert and preserves unusual names", () => {
  for (const name of ["Process", "constructor", "__proto__", "CustomError", ""]) {
    const copy = decodeValue({ __proofciValue: "error", value: [name, "boom"] });
    assert.ok(copy instanceof Error);
    assert.equal(Object.getPrototypeOf(copy), Error.prototype);
    assert.equal(copy.name, name);
    assert.equal(copy.message, "boom");
  }
});

test("encoded rejections and synchronous throws keep their exact Error payloads", async () => {
  const effects = [{ id: "getCount", call: "world.ts::getCount", kind: "read",
    params: [{ kind: "string" }], returns: { kind: "number" } }];
  const invoke = id => Effect.tryPromise({
    try: () => globalThis.__proofciWorld("getCount", [id]),
    catch: u => ({ _tag: "LoadError", message: u instanceof Error ? u.message : "not an error", cause: u }),
  });
  const encoded = { __proofciValue: "error", value: ["TypeError", "boom"] };
  const custom = { __proofciValue: "error", value: ["CustomError", "boom"] };
  const answers = [
    { kind: "TypeError", reject: "boom" },
    { kind: "TypeError", reject: encoded },
    { kind: "TypeError", reject: encoded, sync: true },
    { kind: "CustomError", reject: custom },
    { kind: "CustomError", reject: custom, sync: true },
  ];
  for (const answer of answers) {
    const script = [{ id: "getCount", args: ["a"], answer, turns: 0 }];
    const run = await runAsync(invoke, ["a"], effects, 1, false, { Effect, Cause }, [], script);
    assert.equal(run.outcome.exit._tag, "Failure");
    const failure = Cause.findErrorOption(run.outcome.exit.cause);
    assert.equal(failure._tag, "Some");
    assert.equal(failure.value.message, "boom");
    assert.ok(failure.value.cause instanceof Error);
    assert.equal(failure.value.cause.name, answer.kind);
    assert.equal(failure.value.cause.message, "boom");
    assert.equal(run.traceMatches, true);
    assert.equal(run.trace[0].answer.sync, answer.sync);
  }
});

test("object-system and encoding-reserved keys stay ordinary data", () => {
  const original = { constructor: "data", __proofciValue: "number" };
  Object.defineProperty(original, "__proto__", { value: "data-too", enumerable: true, configurable: true, writable: true });
  const copy = decodeValue(encodeValue(original));
  assert.equal(Object.getPrototypeOf(copy), Object.prototype);
  assert.equal(Object.prototype.hasOwnProperty.call(copy, "__proto__"), true);
  assert.equal(copy.__proto__, "data-too");
  assert.equal(copy.constructor, "data");
  assert.equal(copy.__proofciValue, "number");
});

test("a difference carries the exact input and replays to the recorded outcomes", async () => {
  const { base, head } = changed();
  const first = await run(head, base);
  const entry = first.equivalence["a.ts::f"];
  assert.equal(entry.state, "differ");
  assert.equal(entry.evidence.length, 1);
  const evidence = entry.evidence[0];
  assert.equal(typeof evidence.inputText, "string");
  assert.equal(evidence.input.length, 1);
  assert.equal(evidence.baseOutcome, "returned 0");
  assert.equal(evidence.headOutcome, "returned 1");
  const replay = {
    target: "a.ts::f", input: evidence.input, baseTrace: [], headTrace: [],
    expected: { base: evidence.baseOutcome, head: evidence.headOutcome },
  };
  const second = await run(head, base, replay);
  assert.equal(second.replay.reproduced, true);
  assert.equal(second.replay.outcomeMatchesRecord, true);
  assert.equal(second.replay.inputText, evidence.inputText);
});

test("the same recorded input reports a clean negative when the versions no longer differ", async () => {
  const { base, head } = changed();
  const first = await run(head, base);
  const evidence = first.equivalence["a.ts::f"].evidence[0];
  const replay = {
    target: "a.ts::f", input: evidence.input, baseTrace: [], headTrace: [],
    expected: { base: evidence.baseOutcome, head: evidence.headOutcome },
  };
  const second = await run(base, base, replay);
  assert.equal(second.replay.reproduced, false);
  assert.equal(second.replay.outcomeMatchesRecord, false);
});


test("an async difference replays the recorded effect answer and timing exactly", async () => {
  const base = project({ "a.ts": `export async function f(db: any): Promise<string> {
  try { const v = await db.echo("x"); return "got " + v; } catch { return "err"; }
}
` });
  const head = project({ "a.ts": "export async function f(db: any): Promise<string> { return \"ok\"; }\n" });
  const signatures = { "a.ts::f": { file: "a.ts", name: "f",
    params: [{ kind: "handle", name: "Db" }], result: { kind: "string" }, exported: true, async: true } };
  const effects = [{ id: "echo", call: "Db#echo", kind: "read",
    params: [{ kind: "handle", name: "Db" }, { kind: "string" }], returns: { kind: "string" } }];
  const config = {
    root: head, base, signatures, files: ["a.ts"], imports: {}, cases: 10, effects, broad: false,
  };
  const first = await equivalence({ ...config, out: join(head, "async-eq") });
  const evidence = first.equivalence["a.ts::f"].evidence[0];
  assert.equal(evidence.baseTrace.length, 1);
  assert.equal(evidence.baseTrace[0].id, "echo");
  assert.ok(evidence.baseTrace[0].answer);
  const replay = {
    target: "a.ts::f", input: evidence.input, baseTrace: evidence.baseTrace, headTrace: evidence.headTrace,
    expected: { base: evidence.baseOutcome, head: evidence.headOutcome },
  };
  const second = await equivalence({ ...config, out: join(head, "async-eq-replay"), cases: 1, replay });
  assert.equal(second.replay.reproduced, true);
  assert.equal(second.replay.outcomeMatchesRecord, true);
  assert.equal(second.replay.traceMatchesRecord, true);
  assert.equal(second.replay.baseOutcome, evidence.baseOutcome);
});

test("a changed async effect trace is not an exact replay", async () => {
  const base = project({ "a.ts": `export async function f(db: any): Promise<string> {
  try { const v = await db.echo("x"); return "got " + v; } catch { return "err"; }
}
` });
  const head = project({ "a.ts": "export async function f(db: any): Promise<string> { return \"ok\"; }\n" });
  const signatures = { "a.ts::f": { file: "a.ts", name: "f",
    params: [{ kind: "handle", name: "Db" }], result: { kind: "string" }, exported: true, async: true } };
  const effects = [{ id: "echo", call: "Db#echo", kind: "read",
    params: [{ kind: "handle", name: "Db" }, { kind: "string" }], returns: { kind: "string" } }];
  const config = {
    root: head, base, signatures, files: ["a.ts"], imports: {}, cases: 10, effects, broad: false,
  };
  const first = await equivalence({ ...config, out: join(head, "async-eq-changed-trace") });
  const evidence = first.equivalence["a.ts::f"].evidence[0];
  const changedTrace = structuredClone(evidence.baseTrace);
  changedTrace[0].args[1] = "not the recorded argument";
  const replay = {
    target: "a.ts::f", input: evidence.input, baseTrace: changedTrace, headTrace: evidence.headTrace,
    expected: { base: evidence.baseOutcome, head: evidence.headOutcome },
  };
  const second = await equivalence({ ...config, out: join(head, "async-eq-replay-changed"), cases: 1, replay });
  assert.equal(second.replay.traceMatchesRecord, false);
  assert.notEqual(second.replay.outcomeMatchesRecord && second.replay.traceMatchesRecord, true);
});


test("a bigint broad difference replays exactly", async () => {
  const base = project({ "a.ts": "export function f(x: bigint): bigint { return x + 1n; }\n" });
  const head = project({ "a.ts": "export function f(x: bigint): bigint { return x + 2n; }\n" });
  const first = await equivalence({ root: head, base, out: join(head, "bigint-eq"),
    signatures: {}, files: ["a.ts"], imports: {}, cases: 20 });
  const entry = first.equivalence["a.ts::f"];
  assert.equal(entry.state, "differ");
  const evidence = entry.evidence[0];
  assert.equal(evidence.input[0].__proofciValue, "bigint");
  const replay = {
    target: "a.ts::f", input: evidence.input, baseTrace: [], headTrace: [],
    expected: { base: evidence.baseOutcome, head: evidence.headOutcome },
  };
  const second = await equivalence({ root: head, base, out: join(head, "bigint-eq-replay"),
    signatures: { "a.ts::f": evidence.signature }, files: ["a.ts"], imports: {}, cases: 1, broad: false, replay });
  assert.equal(second.replay.reproduced, true);
  assert.equal(second.replay.outcomeMatchesRecord, true);
  assert.equal(second.replay.inputText, evidence.inputText);
});
