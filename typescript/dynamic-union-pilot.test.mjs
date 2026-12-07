import test from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

const harness = fileURLToPath(new URL("./dynamic-union-pilot.mjs", import.meta.url));
function tmpdir() { return fs.mkdtempSync(path.join(os.tmpdir(), "dynamic-union-pilot-test-")); }
function run(args, cwd = path.resolve(".")) {
  return spawnSync(process.execPath, [harness, ...args], { cwd, encoding: "utf8" });
}
function readJson(file) { return JSON.parse(fs.readFileSync(file, "utf8")); }
function generate() {
  const out = tmpdir();
  const result = run(["generate", "--out", out]);
  assert.equal(result.status, 0, result.stderr);
  return out;
}
function fakeLeanOutputs(out) {
  const expected = readJson(path.join(out, "expected.json"));
  fs.writeFileSync(path.join(out, "correct.stdout"), expected.map((c) => `${c.id} true ${c.expected}`).join("\n") + "\n");
  fs.writeFileSync(path.join(out, "wrong.stdout"), expected.filter((c) => c.target === "src/number.ts::toFloat").map((c) => {
    const tail = c.expected.includes("|") ? c.expected.slice(c.expected.indexOf("|")) : "";
    return `${c.id} true undefined${tail}`;
  }).join("\n") + "\n");
  for (const name of ["correct", "wrong", "proof", "dyn-build"]) fs.writeFileSync(path.join(out, `${name}.status`), "0\n");
}

test("generation records real union refusals, dynamic evidence kinds, diagnostics, and the wrong view", () => {
  const out = generate();
  const report = readJson(path.join(out, "dynamic-pilot-report.json"));
  const byTarget = Object.fromEntries(report.targets.map((t) => [t.target, t]));
  assert.equal(byTarget["src/number.ts::toFloat"].typed.code, "type-union");
  assert.equal(byTarget["src/number.ts::toFloat"].typed.line, 24);
  assert.equal(byTarget["src/number.ts::toInt"].typed.code, "type-union");
  assert.match(byTarget["src/number.ts::toFloat"].evidence.typed_dynamic_bridge, /no typed output exists/);
  assert.doesNotMatch(byTarget["src/number.ts::toFloat"].evidence.typed_dynamic_bridge, /checked|proved/);
  assert.equal(byTarget["src/sliceString.ts::sliceString"].dynamic.status, "unsupported");
  assert.equal(byTarget["src/sliceString.ts::sliceString"].dynamic.line, 62);
  assert.equal(byTarget["src/number.ts::notInFixture"].dynamic.status, "error");
  assert.equal(report.mutation.status, "generated");
  const correct = fs.readFileSync(path.join(out, "PilotNumber.lean"), "utf8");
  const wrong = fs.readFileSync(path.join(out, "PilotNumberWrong.lean"), "utf8");
  assert.notEqual(correct, wrong);
  assert.ok(fs.existsSync(path.join(out, "PilotDiff.lean")));
  assert.equal(report.cases, 15);
});

test("check compares Node expectations with dynamic Lean output and detects the intentional wrong lowering", () => {
  const out = generate();
  fakeLeanOutputs(out);
  const result = run(["check", "--out", out, "--wall", "0.001"]);
  assert.equal(result.status, 0, `${result.stdout}\n${result.stderr}`);
  const report = readJson(path.join(out, "dynamic-pilot-report.json"));
  assert.equal(report.status, "passed");
  assert.equal(report.coverage.differential.agree, 15);
  assert.equal(report.coverage.differential.differ, 0);
  assert.equal(report.mutation.detected, true);
  assert.ok(report.mutation.detected_examples.length > 0);
  assert.match(report.mutation.independent_check, /no typed-to-dynamic bridge/);
  assert.equal(report.proof.status, "checked");
  assert.equal(report.coverage.typed_dynamic_bridges, 0);
  assert.equal(report.wall_seconds, 0.001);
});

test("check fails when the correct dynamic view disagrees with Node", () => {
  const out = generate();
  fakeLeanOutputs(out);
  const correct = fs.readFileSync(path.join(out, "correct.stdout"), "utf8").split("\n");
  correct[0] = correct[0].replace(/^(\S+ true ).*$/, "$1undefined");
  fs.writeFileSync(path.join(out, "correct.stdout"), correct.join("\n"));
  const result = run(["check", "--out", out]);
  assert.equal(result.status, 1, `${result.stdout}\n${result.stderr}`);
  const report = readJson(path.join(out, "dynamic-pilot-report.json"));
  assert.equal(report.coverage.differential.differ, 1);
  assert.match(report.problems.join("\n"), /differs from Node/);
});

test("disabled mode performs no pilot work and reports zero coverage", () => {
  const out = tmpdir();
  const result = run(["run", "--disabled", "--out", out]);
  assert.equal(result.status, 0, result.stderr);
  const report = readJson(path.join(out, "dynamic-pilot-report.json"));
  assert.equal(report.enabled, false);
  assert.equal(report.authoritative, false);
  assert.equal(report.coverage.targets, 0);
  assert.equal(report.coverage.differential.cases, 0);
  assert.equal(typeof report.wall_seconds, "number");
});
