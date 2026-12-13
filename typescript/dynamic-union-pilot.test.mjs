import test, { before, after } from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { runDocker } from "./dynamic-union-pilot.mjs";

const harness = fileURLToPath(new URL("./dynamic-union-pilot.mjs", import.meta.url));
const suiteDir = fs.mkdtempSync(path.join(os.tmpdir(), "dynamic-union-pilot-test-"));
function tmpdir() { return fs.mkdtempSync(path.join(suiteDir, "case-")); }
function run(args, cwd = path.resolve(".")) {
  return spawnSync(process.execPath, [harness, ...args], { cwd, encoding: "utf8" });
}
function readJson(file) { return JSON.parse(fs.readFileSync(file, "utf8")); }
const fixture = tmpdir();
before(() => {
  const result = run(["generate", "--out", fixture]);
  assert.equal(result.status, 0, result.stderr);
});
after(() => fs.rmSync(suiteDir, { recursive: true, force: true }));

function copyFixture() {
  const out = tmpdir();
  fs.cpSync(fixture, out, { recursive: true });
  return out;
}
function fakeLeanOutputs(out) {
  const expected = readJson(path.join(out, "expected.json"));
  fs.writeFileSync(path.join(out, "correct.stdout"), expected.map((c) => `${c.id} true ${c.model === "unmodeled" ? "stuck" : c.expected}`).join("\n") + "\n");
  fs.writeFileSync(path.join(out, "wrong.stdout"), expected.filter((c) => c.target === "src/number.ts::toFloat").map((c) => {
    if (c.model === "unmodeled") return `${c.id} true stuck`;
    const tail = c.expected.includes("|") ? c.expected.slice(c.expected.indexOf("|")) : "";
    const input = tail.slice(1);
    if (c.id.endsWith("#0") || c.id.endsWith("#1")) return `${c.id} true undefined${tail}`;
    if (c.id.endsWith("#2") || c.id.endsWith("#3")) return `${c.id} true ${input}${tail}`;
    return `${c.id} true ${c.expected}`;
  }).join("\n") + "\n");
  for (const name of ["correct", "wrong", "proof", "dyn-build", "PilotNumber.build", "PilotNumberWrong.build"]) fs.writeFileSync(path.join(out, `${name}.status`), "0\n");
}

test("generation records real union refusals, dynamic evidence kinds, diagnostics, and the wrong view", () => {
  const out = copyFixture();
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
  const out = copyFixture();
  fakeLeanOutputs(out);
  const result = run(["check", "--out", out, "--wall", "0.001"]);
  assert.equal(result.status, 0, `${result.stdout}\n${result.stderr}`);
  const report = readJson(path.join(out, "dynamic-pilot-report.json"));
  assert.equal(report.status, "passed");
  assert.equal(report.coverage.differential.agree, 11);
  assert.equal(report.coverage.differential.stuck, 4);
  assert.equal(report.coverage.differential.differ, 0);
  assert.equal(report.mutation.detected, true);
  assert.deepEqual(report.mutation.detected_cases, ["PilotNumber.toFloat#0", "PilotNumber.toFloat#1", "PilotNumber.toFloat#2", "PilotNumber.toFloat#3"]);
  assert.ok(report.mutation.detected_examples.length > 0);
  assert.match(report.mutation.independent_check, /no typed-to-dynamic bridge/);
  assert.equal(report.proof.status, "checked");
  assert.equal(report.coverage.typed_dynamic_bridges, 0);
  assert.equal(report.wall_seconds, 0.001);
});

test("check fails when the correct dynamic view disagrees with Node", () => {
  const out = copyFixture();
  fakeLeanOutputs(out);
  const correct = fs.readFileSync(path.join(out, "correct.stdout"), "utf8").split("\n");
  correct[0] = correct[0].replace(/^(\S+ true )[^|]+(\|.*)$/, "$1undefined$2");
  fs.writeFileSync(path.join(out, "correct.stdout"), correct.join("\n"));
  const result = run(["check", "--out", out]);
  assert.equal(result.status, 1, `${result.stdout}\n${result.stderr}`);
  const report = readJson(path.join(out, "dynamic-pilot-report.json"));
  assert.equal(report.coverage.differential.differ, 1);
  assert.match(report.problems.join("\n"), /genuine disagreements with Node/);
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

test("an empty timed-out wrong run is an invalid control, not seven detections", () => {
  const out = copyFixture();
  fakeLeanOutputs(out);
  fs.writeFileSync(path.join(out, "wrong.stdout"), "");
  fs.writeFileSync(path.join(out, "wrong.status"), "124\n");
  const result = run(["check", "--out", out]);
  assert.equal(result.status, 1, `${result.stdout}\n${result.stderr}`);
  const report = readJson(path.join(out, "dynamic-pilot-report.json"));
  assert.equal(report.mutation.detected, false);
  assert.deepEqual(report.mutation.detected_cases, []);
  assert.equal(report.infrastructure.wrong.state, "timeout");
  assert.equal(report.infrastructure.wrong_rows.missing.length, 9);
  assert.match(report.problems.join("\n"), /wrong dynamic comparison timed out/);
  assert.match(report.problems.join("\n"), /did not produce complete valid comparison evidence/);
});

test("stuck wrong outcomes are unmodeled control rows, not detections", () => {
  const out = copyFixture();
  fakeLeanOutputs(out);
  const lines = fs.readFileSync(path.join(out, "wrong.stdout"), "utf8").trim().split("\n")
    .map((line) => {
      const [id, pre] = line.split(/\s+/);
      return `${id} ${pre} stuck`;
    });
  fs.writeFileSync(path.join(out, "wrong.stdout"), `${lines.join("\n")}\n`);
  const result = run(["check", "--out", out]);
  assert.equal(result.status, 1, `${result.stdout}\n${result.stderr}`);
  const report = readJson(path.join(out, "dynamic-pilot-report.json"));
  assert.equal(report.mutation.detected, false);
  assert.deepEqual(report.mutation.detected_cases, []);
  assert.equal(report.mutation.rows.filter((row) => row.model === "modeled" && row.wrong === "unmodeled").length, 7);
  assert.equal(report.mutation.control.modeled_coverage_ok, false);
  assert.match(report.problems.join("\n"), /did not produce complete valid comparison evidence/);
});

test("unreadable wrong outcomes are malformed control rows, not detections", () => {
  const out = copyFixture();
  fakeLeanOutputs(out);
  const lines = fs.readFileSync(path.join(out, "wrong.stdout"), "utf8").trim().split("\n")
    .map((line) => {
      const [id, pre] = line.split(/\s+/);
      return `${id} ${pre} unreadable-row`;
    });
  fs.writeFileSync(path.join(out, "wrong.stdout"), `${lines.join("\n")}\n`);
  const result = run(["check", "--out", out]);
  assert.equal(result.status, 1, `${result.stdout}\n${result.stderr}`);
  const report = readJson(path.join(out, "dynamic-pilot-report.json"));
  assert.equal(report.mutation.detected, false);
  assert.deepEqual(report.mutation.detected_cases, []);
  assert.equal(report.mutation.rows.filter((row) => row.model === "modeled" && row.wrong === "malformed").length, 7);
  assert.equal(report.mutation.control.rows_ok, false);
  assert.match(report.problems.join("\n"), /wrong dynamic comparison rows/);
});

test("wrong row grammar, empty rows, and missing input echoes are malformed baseline payloads", () => {
  const out = copyFixture();
  fakeLeanOutputs(out);
  const correctFile = path.join(out, "correct.stdout");
  const lines = fs.readFileSync(correctFile, "utf8").trim().split("\n");
  lines[0] = `${lines[0]} extra`;
  lines[1] = lines[1].replace(/\|.*$/, "");
  lines.splice(2, 0, "");
  fs.writeFileSync(correctFile, `${lines.join("\n")}\n`);
  const result = run(["check", "--out", out]);
  assert.equal(result.status, 1, `${result.stdout}\n${result.stderr}`);
  const report = readJson(path.join(out, "dynamic-pilot-report.json"));
  assert.deepEqual(report.case_results.slice(0, 2).map((row) => row.correct_kind), ["malformed", "malformed"]);
  assert.equal(report.coverage.differential.differ, 0);
  assert.equal(report.mutation.detected, false);
  assert.match(report.problems.join("\n"), /correct dynamic comparison rows/);
});

test("out-of-range and non-canonical NaN bit patterns are not completed outcomes", () => {
  const out = copyFixture();
  fakeLeanOutputs(out);
  const correctFile = path.join(out, "correct.stdout");
  const lines = fs.readFileSync(correctFile, "utf8").trim().split("\n");
  for (const [index, bits] of [[0, "18446744073709551616"], [1, "9221120237041090560"]]) {
    lines[index] = lines[index].replace(/^(\S+ true )[^|]+(\|.*)$/, `$1#${bits}$2`);
  }
  fs.writeFileSync(correctFile, `${lines.join("\n")}\n`);
  const result = run(["check", "--out", out]);
  assert.equal(result.status, 1, `${result.stdout}\n${result.stderr}`);
  const report = readJson(path.join(out, "dynamic-pilot-report.json"));
  assert.deepEqual(report.case_results.slice(0, 2).map((row) => row.correct_kind), ["malformed", "malformed"]);
  assert.equal(report.coverage.differential.agree, 9);
  assert.equal(report.mutation.detected, false);
});

test("valid but wrong echoed inputs are not semantic agreements or mutant detections", () => {
  const out = copyFixture();
  fakeLeanOutputs(out);
  const correctFile = path.join(out, "correct.stdout");
  const correct = fs.readFileSync(correctFile, "utf8").trim().split("\n");
  correct[0] = correct[0].replace(/\|.*$/, "|null");
  fs.writeFileSync(correctFile, `${correct.join("\n")}\n`);
  const wrongFile = path.join(out, "wrong.stdout");
  const wrong = fs.readFileSync(wrongFile, "utf8").trim().split("\n");
  wrong[1] = wrong[1].replace(/\|.*$/, "|null");
  fs.writeFileSync(wrongFile, `${wrong.join("\n")}\n`);
  const result = run(["check", "--out", out]);
  assert.equal(result.status, 1, `${result.stdout}\n${result.stderr}`);
  const report = readJson(path.join(out, "dynamic-pilot-report.json"));
  assert.equal(report.case_results[0].classification, "input-mismatch");
  assert.equal(report.coverage.differential.differ, 0);
  assert.equal(report.mutation.rows.find((row) => row.id === "PilotNumber.toFloat#1").wrong, "input-mismatch");
  assert.equal(report.mutation.detected, false);
  assert.deepEqual(report.mutation.detected_cases, []);
  assert.match(report.problems.join("\n"), /echoed the wrong inputs/);
});

test("duplicate and empty expected metadata rows invalidate the comparison contract", () => {
  const out = copyFixture();
  fakeLeanOutputs(out);
  const expectedFile = path.join(out, "expected.json");
  const expected = readJson(expectedFile);
  expected.push(expected[0], {});
  fs.writeFileSync(expectedFile, `${JSON.stringify(expected, null, 2)}\n`);
  const result = run(["check", "--out", out]);
  assert.equal(result.status, 1, `${result.stdout}\n${result.stderr}`);
  const report = readJson(path.join(out, "dynamic-pilot-report.json"));
  assert.ok(report.metadata_errors.some((row) => row.problem === "duplicate metadata case id"));
  assert.ok(report.metadata_errors.some((row) => row.problem === "empty or malformed metadata row"));
  assert.equal(report.mutation.detected, false);
  assert.deepEqual(report.mutation.detected_cases, []);
  assert.match(report.problems.join("\n"), /expected case metadata/);
});

test("a changed wrong precondition is distinguished from a behavior difference", () => {
  const out = copyFixture();
  fakeLeanOutputs(out);
  const lines = fs.readFileSync(path.join(out, "wrong.stdout"), "utf8").trim().split("\n")
    .map((line) => line.replace(/^(\S+) true /, "$1 false "));
  fs.writeFileSync(path.join(out, "wrong.stdout"), `${lines.join("\n")}\n`);
  const result = run(["check", "--out", out]);
  assert.equal(result.status, 1, `${result.stdout}\n${result.stderr}`);
  const report = readJson(path.join(out, "dynamic-pilot-report.json"));
  assert.equal(report.mutation.detected, false);
  assert.deepEqual(report.mutation.detected_cases, []);
  assert.equal(report.mutation.rows.filter((row) => row.model === "modeled" && row.wrong === "precondition-false").length, 7);
  assert.equal(report.mutation.control.modeled_coverage_ok, false);
});

test("duplicated correct rows fail row completeness instead of being overwritten", () => {
  const out = copyFixture();
  fakeLeanOutputs(out);
  const correct = fs.readFileSync(path.join(out, "correct.stdout"), "utf8");
  fs.writeFileSync(path.join(out, "correct.stdout"), `${correct}${correct.split("\n")[0]}\n`);
  const result = run(["check", "--out", out]);
  assert.equal(result.status, 1, `${result.stdout}\n${result.stderr}`);
  const report = readJson(path.join(out, "dynamic-pilot-report.json"));
  assert.deepEqual(report.infrastructure.correct_rows.duplicate, ["PilotNumber.toFloat#0"]);
  assert.match(report.problems.join("\n"), /correct dynamic comparison rows/);
  assert.equal(report.mutation.detected, false);
});

test("silent comparison coverage loss fails against the fixture contract", () => {
  const out = copyFixture();
  fakeLeanOutputs(out);
  const expectedFile = path.join(out, "expected.json");
  const expected = readJson(expectedFile);
  const dropped = expected[0];
  fs.writeFileSync(expectedFile, `${JSON.stringify(expected.slice(1), null, 2)}\n`);
  const correct = fs.readFileSync(path.join(out, "correct.stdout"), "utf8").split("\n").filter((line) => !line.startsWith(`${dropped.id} `));
  fs.writeFileSync(path.join(out, "correct.stdout"), correct.join("\n"));
  const result = run(["check", "--out", out]);
  assert.equal(result.status, 1, `${result.stdout}\n${result.stderr}`);
  const report = readJson(path.join(out, "dynamic-pilot-report.json"));
  assert.ok(report.contract_violations.some((x) => x.kind === "missing-case" && x.case === dropped.id));
  assert.ok(report.contract_violations.some((x) => x.kind === "case-count-mismatch"));
  assert.match(report.problems.join("\n"), /fixture evidence contract/);
});

test("reusing an output directory preserves unrelated files, directories, and symlinks", () => {
  const out = copyFixture();
  const keepFile = path.join(out, "keep.txt");
  const keepDir = path.join(out, "keep-dir");
  const target = path.join(out, "symlink-target.txt");
  const link = path.join(out, "keep-link");
  fs.writeFileSync(keepFile, "keep\n");
  fs.mkdirSync(keepDir);
  fs.writeFileSync(path.join(keepDir, "nested.txt"), "nested\n");
  fs.writeFileSync(target, "target\n");
  fs.symlinkSync(target, link);
  const oleanTarget = tmpdir();
  fs.writeFileSync(path.join(oleanTarget, "victim.txt"), "victim\n");
  fs.symlinkSync(oleanTarget, path.join(out, "olean"), "dir");
  const result = run(["generate", "--out", out]);
  assert.equal(result.status, 0, result.stderr);
  assert.equal(fs.readFileSync(keepFile, "utf8"), "keep\n");
  assert.equal(fs.readFileSync(path.join(keepDir, "nested.txt"), "utf8"), "nested\n");
  assert.equal(fs.lstatSync(link).isSymbolicLink(), true);
  assert.equal(fs.readFileSync(target, "utf8"), "target\n");
  assert.equal(fs.existsSync(path.join(out, "olean")), false);
  assert.equal(fs.readFileSync(path.join(oleanTarget, "victim.txt"), "utf8"), "victim\n");
  assert.equal(readJson(path.join(out, "dynamic-pilot-report.json")).cases, 15);
});

test("difference rows do not count when the wrong module build did not succeed", () => {
  const out = copyFixture();
  fakeLeanOutputs(out);
  fs.writeFileSync(path.join(out, "PilotNumberWrong.build.status"), "1\n");
  const result = run(["check", "--out", out]);
  assert.equal(result.status, 1, `${result.stdout}\n${result.stderr}`);
  const report = readJson(path.join(out, "dynamic-pilot-report.json"));
  assert.equal(report.mutation.detected, false);
  assert.deepEqual(report.mutation.detected_cases, []);
  assert.deepEqual(report.mutation.rejected_difference_cases, ["PilotNumber.toFloat#0", "PilotNumber.toFloat#1", "PilotNumber.toFloat#2", "PilotNumber.toFloat#3"]);
  assert.equal(report.mutation.control.builds_ok, false);
  assert.match(report.problems.join("\n"), /PilotNumberWrong module build exited 1/);
});

test("a missing target or refusal cannot pass against the fixture contract", () => {
  const out = copyFixture();
  fakeLeanOutputs(out);
  const reportFile = path.join(out, "dynamic-pilot-report.json");
  const generated = readJson(reportFile);
  generated.targets = generated.targets.filter((target) => target.target !== "src/sliceString.ts::sliceString");
  generated.targets.find((target) => target.target === "src/number.ts::toFloat").typed = { status: "translated", lean_name: "toFloat" };
  fs.writeFileSync(reportFile, `${JSON.stringify(generated, null, 2)}\n`);
  const result = run(["check", "--out", out]);
  assert.equal(result.status, 1, `${result.stdout}\n${result.stderr}`);
  const report = readJson(reportFile);
  assert.ok(report.contract_violations.some((x) => x.kind === "missing-target" && x.target === "src/sliceString.ts::sliceString"));
  assert.ok(report.contract_violations.some((x) => x.kind === "typed-status-mismatch" && x.target === "src/number.ts::toFloat"));
  assert.match(report.problems.join("\n"), /fixture evidence contract/);
});

test("the required mutation must be generated before comparison evidence counts", () => {
  const out = copyFixture();
  fakeLeanOutputs(out);
  const reportFile = path.join(out, "dynamic-pilot-report.json");
  const generated = readJson(reportFile);
  generated.mutation = { status: "error", reason: "mutation pattern not found" };
  fs.writeFileSync(reportFile, `${JSON.stringify(generated, null, 2)}\n`);
  const result = run(["check", "--out", out]);
  assert.equal(result.status, 1, `${result.stdout}\n${result.stderr}`);
  const report = readJson(reportFile);
  assert.equal(report.mutation.status, "error");
  assert.match(report.problems.join("\n"), /required wrong lowering was not generated/);
});

test("a docker timeout force-removes the named container without waiting for it", async () => {
  const bin = tmpdir();
  const log = path.join(bin, "docker.log");
  const docker = path.join(bin, "docker");
  fs.writeFileSync(docker, `#!/bin/sh
if [ "$1" = rm ]; then echo "$@" >> "${log}"; exit 0; fi
trap '' TERM
sleep 30 >/dev/null 2>&1 </dev/null
`);
  fs.chmodSync(docker, 0o755);
  const out = tmpdir();
  const oldPath = process.env.PATH;
  process.env.PATH = `${bin}:${oldPath}`;
  try {
    const result = await runDocker("fake-image", out, { dockerCpus: "1", dockerMemory: "1g", leanTimeoutSeconds: 1, dockerTimeoutSeconds: 0.2 });
    assert.equal(result.timed_out, true);
    assert.equal(result.status, null);
    assert.equal(result.cleanup.status, 0);
    assert.ok(result.seconds < 5);
    assert.match(fs.readFileSync(log, "utf8"), /-f proofci-dynamic-union-/);
  } finally {
    process.env.PATH = oldPath;
  }
});
