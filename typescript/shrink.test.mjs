import test from "node:test";
import assert from "node:assert/strict";

import { minimizeCounterexample, outcomeFailureClass } from "./differential.mjs";

const NUMBER = { kind: "number" };
const BIGINT = { kind: "bigint" };
const STRING = { kind: "string" };

const minimize = async ({ params, inputs, reproduces, failureClass = "value-mismatch", ...options }) => {
  let evaluations = 0;
  const result = await minimizeCounterexample({
    params,
    inputs,
    failureClass,
    evaluate: async tuple => {
      evaluations += 1;
      return reproduces(tuple) ? { differs: true, class: failureClass } : { differs: false, class: "same" };
    },
    ...options,
  });
  return { result, evaluations };
};

test("array counterexamples shrink to a one-element minimal trigger", async () => {
  const { result, evaluations } = await minimize({
    params: [{ kind: "array", item: NUMBER }],
    inputs: [[10, 20, 30, 42, 50, 60]],
    reproduces: ([xs]) => xs.some(x => x > 35),
  });
  assert.deepEqual(result.inputs, [[36]]);
  assert.equal(result.minimized, true);
  assert.ok(evaluations <= 40, `used ${evaluations} evaluations`);
});

test("structural shrinking advances beyond the first candidate wave", async () => {
  const { result, evaluations } = await minimize({
    params: [{ kind: "array", item: NUMBER }],
    inputs: [[10, 20, 30, 40, 0, 50, 42]],
    reproduces: ([xs]) => xs.some(x => x > 35),
    waveSize: 4,
  });
  assert.deepEqual(result.inputs, [[36]]);
  assert.ok(evaluations > 4, `used only ${evaluations} evaluations`);
});

test("bigint counterexamples binary-shrink to the exact positive threshold", async () => {
  const { result, evaluations } = await minimize({
    params: [BIGINT],
    inputs: [1000000n],
    reproduces: ([x]) => x >= 100n,
  });
  assert.deepEqual(result.inputs, [100n]);
  assert.ok(evaluations <= 40, `used ${evaluations} evaluations`);
});

test("batched bigint evaluation reaches the same exact threshold", async () => {
  const batches = [];
  const result = await minimizeCounterexample({
    params: [BIGINT],
    inputs: [1000000n],
    failureClass: "value-mismatch",
    waveSize: 8,
    evaluateBatch: async tuples => {
      batches.push(tuples.length);
      return tuples.map(([x]) => {
        const differs = x >= 100n;
        return { differs, class: differs ? "value-mismatch" : "same" };
      });
    },
  });
  assert.deepEqual(result.inputs, [100n]);
  assert.ok(batches.length > 0, "expected batched evaluation");
  assert.ok(batches.every(size => size <= 8));
});

test("negative integer counterexamples binary-shrink to the exact negative threshold", async () => {
  const { result, evaluations } = await minimize({
    params: [NUMBER],
    inputs: [-987654],
    reproduces: ([x]) => x <= -10,
  });
  assert.deepEqual(result.inputs, [-10]);
  assert.ok(evaluations <= 40, `used ${evaluations} evaluations`);
});

test("negative zero is not preserved when positive zero reproduces the failure", async () => {
  const { result } = await minimize({
    params: [NUMBER],
    inputs: [-0],
    reproduces: () => true,
  });
  assert.deepEqual(result.inputs, [0]);
  assert.equal(Object.is(result.inputs[0], -0), false);
});

test("long strings shrink to a minimal reproducing string", async () => {
  const { result } = await minimize({
    params: [STRING],
    inputs: ["xxxxxabzzzzzz"],
    reproduces: ([s]) => s.includes("ab"),
  });
  assert.deepEqual(result.inputs, ["ab"]);
});

test("records shrink irrelevant fields while preserving the minimal trigger field", async () => {
  const params = [{
    kind: "record",
    lean: "Input",
    fields: [
      { name: "trigger", type: NUMBER },
      { name: "count", type: NUMBER },
      { name: "label", type: STRING },
      { name: "enabled", type: { kind: "boolean" } },
      { name: "note", type: { kind: "optional", nothing: "null", inner: STRING } },
    ],
  }];
  const inputs = [{ trigger: 50, count: 99, label: "verbose", enabled: true, note: "noise" }];
  const { result } = await minimize({
    params,
    inputs,
    reproduces: ([x]) => x.trigger >= 10,
  });
  assert.deepEqual(result.inputs, [{ trigger: 10, count: 0, label: "", enabled: false, note: null }]);
});

test("recursive records shrink without rejecting their recursive schema", async () => {
  const item = {
    kind: "record", lean: "Item",
    fields: [
      { name: "value", type: NUMBER },
      { name: "next", type: { kind: "optional", nothing: "null", inner: { kind: "recursive", lean: "Item" } } },
    ],
  };
  const params = [{ kind: "optional", nothing: "null", inner: item }];
  const { result, evaluations } = await minimize({
    params,
    inputs: [{ value: 748, next: { value: 748, next: null } }],
    reproduces: ([x]) => x?.next != null,
  });
  assert.deepEqual(result.inputs, [{ value: 0, next: { value: 0, next: null } }]);
  assert.ok(evaluations > 0);
});

test("failure-class preservation rejects throw-vs-return and model-limit classes", async () => {
  const evaluate = async ([x]) => {
    if (x < 0) return { differs: true, class: "throw-vs-return" };
    if (x >= 10) return { differs: true, class: "value-mismatch" };
    if (x === 4) return { differs: false, class: "failed" };
    return { differs: false, class: "same" };
  };
  const result = await minimizeCounterexample({
    params: [NUMBER], inputs: [50], failureClass: "value-mismatch", evaluate,
  });
  assert.deepEqual(result.inputs, [10]);
  assert.notEqual(result.inputs[0], -1);
  assert.equal(result.verdict.class, "value-mismatch");
});

test("shrinking is deterministic", async () => {
  const run = () => minimize({
    params: [{ kind: "array", item: NUMBER }],
    inputs: [[10, 20, 30, 42, 50, 60]],
    reproduces: ([xs]) => xs.some(x => x > 35),
  });
  const first = await run(), second = await run();
  assert.deepEqual(first.result.inputs, second.result.inputs);
  assert.equal(first.evaluations, second.evaluations);
});

test("a strict step budget always returns a verified reproducing input", async () => {
  const { result, evaluations } = await minimize({
    params: [NUMBER],
    inputs: [1000000],
    reproduces: ([x]) => x >= 100,
    maxSteps: 2,
  });
  assert.ok(evaluations <= 2);
  assert.ok(result.inputs[0] >= 100);
  assert.equal(result.minimized, result.inputs[0] !== 1000000);
});

test("outcome classes distinguish value mismatches and throw/return orientation", () => {
  assert.equal(outcomeFailureClass("returned 1", "returned 2"), "value-mismatch");
  assert.equal(outcomeFailureClass("threw Error: x", "returned 1"), "throw-vs-return");
  assert.equal(outcomeFailureClass("returned 1", "threw Error: x"), "return-vs-throw");
  assert.equal(outcomeFailureClass("threw Error: x", "threw Error: y"), "throw-mismatch");
  const outcome = (calls, result) => JSON.stringify({ calls, result });
  assert.equal(outcomeFailureClass(outcome([["read", [1]]], "fulfilled 2"), outcome([["read", [2]]], "fulfilled 2")), "trace-mismatch");
  assert.equal(outcomeFailureClass(outcome([["read", [1]]], "fulfilled 2"), outcome([["read", [2]]], "fulfilled 3")), "value-and-trace-mismatch");
  assert.equal(outcomeFailureClass(outcome([["read", [1]]], "fulfilled 2"), outcome([["read", [1]]], "fulfilled 3")), "value-mismatch");
});

import { mkdtempSync, mkdirSync, rmSync, writeFileSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";
import { after as afterAll } from "node:test";
import { equivalence } from "./differential.mjs";

const shrinkRoot = mkdtempSync(join(tmpdir(), "proofci-shrink-"));
afterAll(() => rmSync(shrinkRoot, { recursive: true, force: true }));
let shrinkProjects = 0;
const shrinkProject = files => {
  const dir = join(shrinkRoot, `p${shrinkProjects++}`);
  for (const [path, text] of Object.entries(files)) {
    mkdirSync(join(dir, path.split("/").slice(0, -1).join("/")), { recursive: true });
    writeFileSync(join(dir, path), text);
  }
  return dir;
};

test("equivalence evidence is minimized and carries truthful shrink metadata", async () => {
  const source = offset => `export function f(xs: number[]): number {
  return xs.some(x => x > 35) ? xs[0] + ${offset} : 0;
}
`;
  const base = shrinkProject({ "a.ts": source(0) });
  const head = shrinkProject({ "a.ts": source(1) });
  const signatures = {
    "a.ts::f": { file: "a.ts", name: "f", params: [{ kind: "array", item: NUMBER }],
      result: NUMBER, exported: true, async: false },
  };
  const result = await equivalence({ root: head, base, out: join(head, "eq"), signatures,
    files: ["a.ts"], imports: {}, cases: 100, broad: false });
  const entry = result.equivalence["a.ts::f"];
  assert.equal(entry.state, "differ");
  assert.deepEqual(entry.evidence[0].input, [[36]]);
  assert.equal(entry.evidence[0].inputText, "[[36]]");
  assert.equal(entry.evidence[0].minimization.minimized, true);
  assert.equal(entry.evidence[0].minimization.failure_class, "value-mismatch");
  assert.ok(entry.evidence[0].minimization.shrink_steps <= 40);
  assert.ok(entry.evidence[0].minimization.original_args);
});

test("equivalence minimization never crosses from value mismatch into throw-vs-return", async () => {
  const base = shrinkProject({ "a.ts": `export function f(x: number): number {
  if (x < 0) throw new Error("negative");
  return x >= 10 ? x : 0;
}
` });
  const head = shrinkProject({ "a.ts": `export function f(x: number): number {
  if (x < 0) throw new Error("negative");
  return x >= 10 ? x + 1 : 0;
}
` });
  const signatures = {
    "a.ts::f": { file: "a.ts", name: "f", params: [NUMBER], result: NUMBER, exported: true, async: false },
  };
  const result = await equivalence({ root: head, base, out: join(head, "eq"), signatures,
    files: ["a.ts"], imports: {}, cases: 100, broad: false,
    literals: { "a.ts::f": { numbers: [50] } } });
  const entry = result.equivalence["a.ts::f"];
  assert.equal(entry.state, "differ");
  assert.deepEqual(entry.evidence[0].input, [10]);
  assert.equal(entry.evidence[0].minimization.failure_class, "value-mismatch");
  assert.match(entry.evidence[0].baseOutcome, /^returned 10$/);
  assert.match(entry.evidence[0].headOutcome, /^returned 11$/);
});
