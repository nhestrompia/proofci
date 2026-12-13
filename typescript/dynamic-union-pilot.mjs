// Opt-in advisory pilot for pure TypeScript functions whose untagged unions the
// production typed translator refuses. It reports dynamic evidence only as
// dynamic evidence: a Node/dynamic-Lean differential or a proof about Dyn.M is
// never called a typed-to-dynamic bridge.
import fs from "node:fs";
import path from "node:path";
import { spawn, spawnSync } from "node:child_process";
import { randomUUID } from "node:crypto";
import { fileURLToPath } from "node:url";
import ts from "typescript";
import { translate as typedTranslate } from "./translate.mjs";
import { refusalCode } from "./hints.mjs";
import { translate as dynTranslate, lean as dynLean, Unsupported as DynUnsupported } from "../spike/dynamic/dyn.mjs";
import { bits, show } from "../spike/dynamic/render.mjs";

const here = path.dirname(fileURLToPath(import.meta.url));
const repoRoot = path.resolve(here, "..");
const fixtureRoot = path.join(repoRoot, "tests/fixtures/dynamic-union-pilot");
const defaultConfig = path.join(fixtureRoot, "pilot.json");
const defaultOut = path.join(repoRoot, ".scratch/dynamic-union-pilot");

function readJson(file) { return JSON.parse(fs.readFileSync(file, "utf8")); }
function writeJson(file, value) { fs.mkdirSync(path.dirname(file), { recursive: true }); fs.writeFileSync(file, `${JSON.stringify(value, null, 2)}\n`); }
function targetId(file, name) { return `${file}::${name}`; }
function diagnostic(text) {
  const message = String(text);
  const [first, ...rest] = message.split("\n");
  const m = first.match(/^(.*?):(\d+): (.*)$/);
  const hintLine = rest.find((line) => line.startsWith("How to fix: "));
  return {
    message: first,
    ...(m ? { file: m[1], line: Number(m[2]), detail: m[3] } : {}),
    ...(hintLine ? { hint: hintLine.slice("How to fix: ".length) } : {}),
  };
}

function decodeValue(x) {
  if (x && typeof x === "object" && !Array.isArray(x) && Object.keys(x).length === 1) {
    if (Object.hasOwn(x, "undefined") && x.undefined === true) return undefined;
    if (Object.hasOwn(x, "null") && x.null === true) return null;
    if (Object.hasOwn(x, "string") && typeof x.string === "string") return x.string;
    if (Object.hasOwn(x, "boolean") && typeof x.boolean === "boolean") return x.boolean;
    if (Object.hasOwn(x, "number")) {
      const n = x.number;
      if (n === "NaN") return NaN;
      if (n === "Infinity") return Infinity;
      if (n === "-Infinity") return -Infinity;
      if (typeof n === "number" && Number.isFinite(n)) return n;
    }
  }
  throw new Error(`unsupported case value ${JSON.stringify(x)}`);
}
function leanString(s) {
  for (const c of s) if (c.codePointAt(0) > 0xffff) throw new Error("the pilot's fixed cases are BMP-only");
  return JSON.stringify(s);
}
function encodeLeanValue(x) {
  if (x === undefined) return ".undef";
  if (x === null) return ".null";
  if (typeof x === "boolean") return `(.bool ${x})`;
  if (typeof x === "number") return `(.num (F64.ofBits ${bits(x)}))`;
  if (typeof x === "string") return `(str ${leanString(x)})`;
  throw new Error("the union pilot is deliberately limited to primitive inputs");
}
function loadNodeModule(file) {
  const source = fs.readFileSync(file, "utf8");
  const js = ts.transpileModule(source, { compilerOptions: { target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.CommonJS } }).outputText;
  return new Function("exports", `${js}\nreturn exports;`)({});
}

function evalNodePayload(payloadFile) {
  const jobs = readJson(payloadFile);
  const results = [];
  const modules = new Map();
  for (const job of jobs) {
    if (!modules.has(job.file)) modules.set(job.file, loadNodeModule(job.file));
    const mod = modules.get(job.file);
    const args = job.encodedArgs.map(decodeValue);
    let result, thrown = false;
    try { result = mod[job.function](...args); } catch { thrown = true; }
    results.push({ id: job.id, expected: `${thrown ? "throw" : show(result)}|${args.map((x) => show(x)).join("|")}` });
  }
  process.stdout.write(JSON.stringify(results));
}

function typedOutcome(root, target) {
  try {
    const result = typedTranslate({ root, module: "PilotTypedProbe", targets: [target], stubs: false, requireTypes: true });
    const failure = result.failures?.[target];
    return failure
      ? { status: "refused", code: refusalCode(failure.split("\n")[0].replace(/^\S*:\d+: /, "")), ...diagnostic(failure) }
      : { status: "translated", lean_name: result.names?.[target] };
  } catch (error) {
    return { status: "error", ...diagnostic(error.message ?? error) };
  }
}

function dynamicModule(root, moduleConfig) {
  const file = path.join(root, moduleConfig.file);
  try {
    const translated = dynTranslate(file, moduleConfig.targets);
    return { status: "translated", lean: dynLean(translated, moduleConfig.namespace) };
  } catch (error) {
    const outcome = { status: error instanceof DynUnsupported ? "unsupported" : "error", ...diagnostic(error.message ?? error) };
    return outcome;
  }
}

function diffLine(namespace, fn, id, args) {
  const vals = args.map(encodeLeanValue);
  const list = `[${vals.join(", ")}]`;
  return `#eval let h : Heap := []; IO.println ("${id} " ++ toString (decide (${namespace}.${fn}.pre ${vals.join(" ")} h)) ++ " " ++ report (${namespace}.${fn} ${vals.join(" ")} h) ${list})`;
}

function sameBehavior(a, b) {
  return a === b;
}

const UINT64_MAX = (1n << 64n) - 1n;
const UINT52_MASK = (1n << 52n) - 1n;

function validNumberEncoding(text) {
  if (text === "NaN") return true;
  if (!/^#(?:0|[1-9][0-9]*)$/.test(text)) return false;
  const value = BigInt(text.slice(1));
  if (value > UINT64_MAX) return false;
  const exponent = (value >> 52n) & 0x7ffn;
  const mantissa = value & UINT52_MASK;
  return !(exponent === 0x7ffn && mantissa !== 0n);
}

function validStringEncoding(text) {
  const m = text.match(/^s\[((?:0|[1-9][0-9]*)(?:,(?:0|[1-9][0-9]*))*)?\]$/);
  if (!m) return false;
  return (m[1] ?? "").split(",").filter((x) => x !== "").every((x) => Number(x) <= 0xffff);
}

function validBigIntEncoding(text) {
  return /^(?:0|[1-9][0-9]*|-[1-9][0-9]*)n$/.test(text);
}

function validPrimitiveEncoding(text) {
  return ["undefined", "null", "true", "false"].includes(text)
    || validNumberEncoding(text)
    || validStringEncoding(text)
    || validBigIntEncoding(text);
}

function parsePilotPayload(text, inputs) {
  if (text === "stuck") return { ok: true, stuck: true };
  const parts = text.split("|");
  const wantedParts = inputs.length === 0 ? 2 : inputs.length + 1;
  if (parts.length !== wantedParts || (inputs.length === 0 && parts[1] !== "")) {
    return { ok: false, problem: `expected ${inputs.length} echoed input${inputs.length === 1 ? "" : "s"}` };
  }
  const [outcome, ...echo] = inputs.length === 0 ? [parts[0]] : parts;
  if (outcome !== "throw" && !validPrimitiveEncoding(outcome)) return { ok: false, problem: "outcome is outside the pilot primitive result encoding" };
  if (echo.some((x) => !validPrimitiveEncoding(x))) return { ok: false, problem: "an echoed input is outside the pilot primitive encoding" };
  return { ok: true, stuck: false, outcome, inputs: echo };
}

function sameInputs(actual, expected) {
  return actual.length === expected.length && actual.every((x, i) => x === expected[i]);
}

function validateExpectedMetadata(raw) {
  const errors = [];
  const rows = [];
  const seen = new Set();
  if (!Array.isArray(raw)) return { rows, errors: [{ row: null, problem: "expected case metadata is not an array" }] };
  raw.forEach((entry, index) => {
    const label = entry && typeof entry === "object" && typeof entry.id === "string" && entry.id ? entry.id : `row ${index}`;
    const fail = (problem) => errors.push({ row: label, problem });
    if (!entry || typeof entry !== "object" || Array.isArray(entry) || Object.keys(entry).length === 0) {
      fail("empty or malformed metadata row");
      return;
    }
    const { id, target, module, model, expected, inputs } = entry;
    let valid = true;
    const need = (condition, problem) => { if (!condition) { fail(problem); valid = false; } };
    need(typeof id === "string" && /^\S+#(?:0|[1-9][0-9]*)$/.test(id), "missing or malformed case id");
    need(typeof target === "string" && target.length > 0, "missing target");
    need(typeof module === "string" && module.length > 0, "missing module");
    need(model === undefined || ["modeled", "unmodeled"].includes(model), "unsupported model");
    need(Array.isArray(inputs) && inputs.every((x) => typeof x === "string" && validPrimitiveEncoding(x)), "missing or malformed input metadata");
    need(typeof expected === "string" && expected.length > 0, "missing expected outcome payload");
    if (!valid) return;
    if (seen.has(id)) {
      fail("duplicate metadata case id");
      return;
    }
    seen.add(id);
    const parsed = parsePilotPayload(expected, inputs);
    if (!parsed.ok) {
      fail(`malformed expected payload: ${parsed.problem}`);
      return;
    }
    if (parsed.stuck) {
      fail("Node expectation payload cannot be stuck");
      return;
    }
    if (!sameInputs(parsed.inputs, inputs)) {
      fail("expected payload does not echo its input metadata");
      return;
    }
    rows.push({ ...entry, model: model ?? "modeled", expectedOutcome: parsed.outcome });
  });
  return { rows, errors };
}

const coreArtifactNames = [
  ".dynamic-union-pilot-out",
  "dynamic-pilot-report.json",
  "expected.json",
  "node-input.json",
  "PilotDiff.lean",
  "PilotWrongDiff.lean",
  "docker.stdout",
  "docker.stderr",
];
for (const phase of ["correct", "wrong", "proof", "dyn-build"]) {
  for (const ext of ["stdout", "stderr", "status"]) coreArtifactNames.push(`${phase}.${ext}`);
}

function removeFileArtifact(file) {
  const st = fs.lstatSync(file, { throwIfNoEntry: false });
  if (!st) return;
  if (st.isDirectory() && !st.isSymbolicLink()) {
    throw new Error(`pilot artifact path is a directory and will not be removed recursively: ${file}`);
  }
  fs.rmSync(file, { force: true });
}

function prepareOutDir(outDir, ownedArtifacts = []) {
  const marker = path.join(outDir, ".dynamic-union-pilot-out");
  if (fs.existsSync(outDir)) {
    if (!fs.statSync(outDir).isDirectory()) throw new Error(`pilot output path is not a directory: ${outDir}`);
    if (!fs.existsSync(marker) && fs.readdirSync(outDir).length) {
      throw new Error(`pilot output directory is not empty and was not created by this harness: ${outDir}`);
    }
    if (fs.existsSync(marker)) {
      const owned = new Set([...coreArtifactNames, ...ownedArtifacts]);
      for (const name of owned) removeFileArtifact(path.join(outDir, name));
      const olean = path.join(outDir, "olean");
      const oleanStat = fs.lstatSync(olean, { throwIfNoEntry: false });
      if (oleanStat?.isSymbolicLink()) fs.rmSync(olean, { force: true });
    }
  }
  fs.mkdirSync(outDir, { recursive: true });
  fs.writeFileSync(marker, "created by typescript/dynamic-union-pilot.mjs\n");
}

function artifactNames(config) {
  const names = [...coreArtifactNames];
  for (const moduleConfig of config.modules) {
    const namespace = moduleConfig.namespace;
    names.push(`${namespace}.lean`, `${namespace}.build.stdout`, `${namespace}.build.stderr`, `${namespace}.build.status`);
  }
  if (config.mutation?.module) {
    const wrong = `${config.mutation.module}Wrong`;
    names.push(`${wrong}.lean`, `${wrong}.build.stdout`, `${wrong}.build.stderr`, `${wrong}.build.status`);
  }
  return [...new Set(names)];
}

function expectedEvidence(config) {
  const targets = {};
  const cases = {};
  for (const moduleConfig of config.modules) {
    for (const name of moduleConfig.targets) {
      const id = targetId(moduleConfig.file, name);
      if (targets[id]) throw new Error(`duplicate pilot target in fixture contract: ${id}`);
      targets[id] = {
        typed_status: moduleConfig.expect?.typed?.status,
        typed_code: moduleConfig.expect?.typed?.code,
        dynamic_status: moduleConfig.expect?.dynamic,
      };
      (config.cases[id] ?? []).forEach((entry, index) => {
        const model = entry.model ?? "modeled";
        if (!["modeled", "unmodeled"].includes(model)) throw new Error(`unsupported model expectation for ${id} case ${index}: ${model}`);
        cases[`${moduleConfig.namespace}.${name}#${index}`] = { target: id, model };
      });
    }
  }
  for (const id of Object.keys(config.cases ?? {})) {
    if (!targets[id]) throw new Error(`pilot cases name a target outside the fixture contract: ${id}`);
  }
  return {
    targets,
    cases,
    proof: config.proof,
    mutation: config.mutation ? { required: config.mutation.required === true, target: config.mutation.target, module: config.mutation.module } : { required: false },
  };
}

function makeArtifacts(config, configDir, outDir) {
  const artifacts = artifactNames(config);
  prepareOutDir(outDir, artifacts);
  const evidenceContract = expectedEvidence(config);
  const resources = config.resources;
  const modules = [];
  const targets = [];
  const allCases = [];
  const pendingNode = [];
  const errors = [];
  let totalTargets = 0;

  for (const moduleConfig of config.modules) {
    totalTargets += moduleConfig.targets.length;
  }
  if (totalTargets > resources.maxTargets) throw new Error(`pilot target bound exceeded: ${totalTargets} > ${resources.maxTargets}`);

  for (const moduleConfig of config.modules) {
    const dynamic = dynamicModule(configDir, moduleConfig);
    const moduleOut = {
      namespace: moduleConfig.namespace,
      file: moduleConfig.file,
      provenance: moduleConfig.provenance,
      status: dynamic.status,
      ...(dynamic.message ? diagnostic(dynamic.message) : {}),
    };
    modules.push(moduleOut);
    if (dynamic.status === "translated") {
      fs.writeFileSync(path.join(outDir, `${moduleConfig.namespace}.lean`), dynamic.lean);
    }
    for (const name of moduleConfig.targets) {
      const id = targetId(moduleConfig.file, name);
      const typed = typedOutcome(configDir, id);
      const target = {
        target: id,
        module: moduleConfig.namespace,
        typed,
        dynamic: dynamic.status === "translated"
          ? { status: "translated", artifact: `${moduleConfig.namespace}.lean` }
          : { status: dynamic.status, ...diagnostic(dynamic.message ?? "") },
        evidence: {
          typed_dynamic_bridge: "not-available: typed translation did not produce a view for this target",
          dynamic_proof: "not-available",
          dynamic_differential: "not-run",
        },
      };
      if (typed.status === "refused") {
        target.evidence.typed_dynamic_bridge = "not-available: typed path refused this target; no typed output exists to bridge";
      } else if (typed.status === "translated") {
        target.evidence.typed_dynamic_bridge = "not-run: pilot target is no longer a typed-path refusal";
      }
      targets.push(target);
      const cases = config.cases[id] ?? [];
      if (cases.length > resources.maxCasesPerFunction) throw new Error(`case bound exceeded for ${id}`);
      if (dynamic.status === "translated" && cases.length) {
        cases.forEach((entry, index) => {
          const caseId = `${moduleConfig.namespace}.${name}#${index}`;
          pendingNode.push({
            id: caseId,
            target: id,
            module: moduleConfig.namespace,
            function: name,
            file: path.join(configDir, moduleConfig.file),
            encodedArgs: entry.args,
            model: entry.model ?? "modeled",
          });
        });
      }
    }
  }

  if (pendingNode.length) {
    const payload = path.join(outDir, "node-input.json");
    writeJson(payload, pendingNode);
    const child = spawnSync(process.execPath, [fileURLToPath(import.meta.url), "eval-node", payload], {
      encoding: "utf8",
      timeout: resources.nodeTimeoutMs,
    });
    if (child.error || child.status !== 0) {
      errors.push({
        phase: "node-differential-input-generation",
        message: child.error?.message ?? child.stderr.trim().split("\n").at(-1) ?? `Node exited ${child.status}`,
        timeout_ms: resources.nodeTimeoutMs,
      });
    } else {
      const rows = JSON.parse(child.stdout);
      const expected = new Map();
      const duplicateRows = [];
      const malformedRows = [];
      if (!Array.isArray(rows)) {
        errors.push({ phase: "node-differential-input-generation", message: "Node expectation output is not an array" });
      } else {
        rows.forEach((row, index) => {
          if (!row || typeof row !== "object" || Array.isArray(row)
            || typeof row.id !== "string" || !row.id
            || typeof row.expected !== "string" || !row.expected) {
            malformedRows.push(`row ${index}`);
            return;
          }
          if (expected.has(row.id)) duplicateRows.push(row.id);
          else expected.set(row.id, row.expected);
        });
      }
      if (duplicateRows.length) errors.push({ phase: "node-differential-input-generation", message: `duplicate Node expectation rows: ${duplicateRows.join(", ")}` });
      if (malformedRows.length) errors.push({ phase: "node-differential-input-generation", message: `empty or malformed Node expectation rows: ${malformedRows.join(", ")}` });
      for (const job of pendingNode) {
        if (!expected.has(job.id)) {
          errors.push({ phase: "node-differential-input-generation", message: `missing Node expectation row: ${job.id}` });
          continue;
        }
        const args = job.encodedArgs.map(decodeValue);
        const inputs = args.map((x) => show(x));
        const expectedPayload = expected.get(job.id);
        const parsed = parsePilotPayload(expectedPayload, inputs);
        if (!parsed.ok || parsed.stuck || !sameInputs(parsed.inputs, inputs)) {
          errors.push({ phase: "node-differential-input-generation", message: `malformed Node expectation row: ${job.id}` });
          continue;
        }
        allCases.push({
          id: job.id,
          target: job.target,
          module: job.module,
          function: job.function,
          model: job.model,
          args,
          inputs,
          expected: expectedPayload,
          expectedOutcome: parsed.outcome,
        });
      }
    }
  }

  const byModule = new Map();
  for (const c of allCases) {
    if (!byModule.has(c.module)) byModule.set(c.module, []);
    byModule.get(c.module).push(c);
  }
  const imports = [...byModule.keys()].map((m) => `import ${m}`).join("\n");
  const correctLines = allCases.map((c) => diffLine(c.module, c.function, c.id, c.args));
  fs.writeFileSync(path.join(outDir, "PilotDiff.lean"), `${imports}\nopen Core Dyn\n\n${correctLines.join("\n")}\n`);

  const mutation = config.mutation;
  let mutationOut = { status: "not-configured" };
  if (mutation) {
    const correctFile = path.join(outDir, `${mutation.module}.lean`);
    if (!fs.existsSync(correctFile)) {
      mutationOut = { status: "error", reason: "mutation target module was not translated" };
    } else {
      const correct = fs.readFileSync(correctFile, "utf8");
      if (!correct.includes(mutation.find)) {
        mutationOut = { status: "error", reason: "mutation pattern not found", find: mutation.find };
      } else {
        const wrong = correct.replace(mutation.find, mutation.replace);
        fs.writeFileSync(path.join(outDir, `${mutation.module}Wrong.lean`), wrong);
        const wrongCases = allCases.filter((c) => c.target === mutation.target);
        const wrongLines = wrongCases.map((c) => diffLine(c.module, c.function, c.id, c.args));
        fs.writeFileSync(path.join(outDir, "PilotWrongDiff.lean"), `import ${mutation.module}Wrong\nopen Core Dyn\n\n${wrongLines.join("\n")}\n`);
        mutationOut = { status: "generated", target: mutation.target, module: mutation.module, note: mutation.note, artifact: `${mutation.module}Wrong.lean` };
      }
    }
  }

  writeJson(path.join(outDir, "expected.json"), allCases.map(({ id, target, module, model, inputs, expected }) => ({ id, target, module, model, inputs, expected })));
  const report = {
    version: 1,
    enabled: true,
    authoritative: false,
    evidence_note: "dynamic-proof and dynamic-differential are evidence about spike/dynamic's Dyn.M semantics only; typed-dynamic-bridge is reported separately and is never inferred when the typed path refused a target",
    resources: config.resources,
    expected_evidence: evidenceContract,
    modules,
    targets,
    mutation: mutationOut,
    cases: allCases.length,
    errors,
    status: "generated",
  };
  writeJson(path.join(outDir, "dynamic-pilot-report.json"), report);
  return report;
}

function parseOutput(file) {
  const rows = new Map();
  const malformed = [];
  if (!fs.existsSync(file)) return { rows, malformed, missing_file: true };
  const outputLines = fs.readFileSync(file, "utf8").split("\n");
  outputLines.forEach((line, index) => {
    if (!line.trim()) {
      if (!(index === outputLines.length - 1 && line === "")) malformed.push({ line: index + 1, text: line, problem: "empty output row" });
      return;
    }
    const strict = line.match(/^(\S+) (true|false) (\S+)$/);
    let id, pre, payload, grammar = true;
    if (strict) {
      [id, pre, payload] = strict.slice(1);
    } else {
      malformed.push({ line: index + 1, text: line });
      const loose = line.trim().split(/\s+/);
      [id, pre] = loose;
      payload = loose.slice(2).join(" ");
      grammar = false;
    }
    if (!id?.includes("#")) return;
    const row = rows.get(id);
    if (row) row.count++;
    else rows.set(id, { pre, out: payload, count: 1, line: index + 1, grammar });
  });
  return { rows, malformed, missing_file: false };
}

function classifyDynamicRow(row, c) {
  if (!row) return { kind: "missing" };
  if (row.count !== 1) return { kind: "duplicate" };
  if (!row.grammar || !["true", "false"].includes(row.pre) || !row.out) return { kind: "malformed", problem: "row does not match `<case> <precondition> <report>`" };
  const inputs = Array.isArray(c.inputs) ? c.inputs : [];
  const parsed = parsePilotPayload(row.out, inputs);
  if (!parsed.ok) return { kind: "malformed", problem: parsed.problem };
  if (row.pre !== "true") return { kind: "precondition-false", outcome: parsed.stuck ? "stuck" : parsed.outcome, inputs: parsed.inputs ?? [] };
  if (parsed.stuck) return { kind: "unmodeled" };
  if (!sameInputs(parsed.inputs, inputs)) return { kind: "input-mismatch", outcome: parsed.outcome, inputs: parsed.inputs };
  return { kind: "completed", outcome: parsed.outcome, inputs: parsed.inputs };
}

function rowCoverage(rows, expectedIds) {
  const wanted = new Set(expectedIds);
  const missing = expectedIds.filter((id) => !rows.has(id));
  const duplicate = expectedIds.filter((id) => (rows.get(id)?.count ?? 0) > 1);
  const extra = [...rows.keys()].filter((id) => !wanted.has(id));
  return { expected: expectedIds.length, present: expectedIds.length - missing.length, missing, duplicate, extra, ok: !missing.length && !duplicate.length && !extra.length };
}

function statusOf(outDir, name) {
  const file = path.join(outDir, `${name}.status`);
  if (!fs.existsSync(file)) return null;
  const text = fs.readFileSync(file, "utf8").trim();
  return /^-?\d+$/.test(text) ? Number(text) : null;
}
function textOf(outDir, name) {
  const file = path.join(outDir, name);
  return fs.existsSync(file) ? fs.readFileSync(file, "utf8") : "";
}

function executionState(outDir, name) {
  const status = statusOf(outDir, name);
  return {
    status,
    state: status === 0 ? "ok" : status === null ? "missing" : status === 124 ? "timeout" : "error",
  };
}

function validateEvidenceContract(report, expected) {
  const violations = [];
  const contract = report.expected_evidence;
  if (!contract || typeof contract !== "object" || !contract.targets || !contract.cases) {
    return [{ kind: "missing-contract", problem: "generated report does not carry the fixture evidence contract" }];
  }
  const actualTargets = new Map((report.targets ?? []).map((target) => [target.target, target]));
  for (const [id, want] of Object.entries(contract.targets)) {
    const actual = actualTargets.get(id);
    if (!actual) {
      violations.push({ kind: "missing-target", target: id });
      continue;
    }
    if (want.typed_status && actual.typed?.status !== want.typed_status) {
      violations.push({ kind: "typed-status-mismatch", target: id, expected: want.typed_status, actual: actual.typed?.status });
    }
    if (want.typed_code && actual.typed?.code !== want.typed_code) {
      violations.push({ kind: "typed-refusal-mismatch", target: id, expected: want.typed_code, actual: actual.typed?.code });
    }
    if (want.dynamic_status && actual.dynamic?.status !== want.dynamic_status) {
      violations.push({ kind: "dynamic-status-mismatch", target: id, expected: want.dynamic_status, actual: actual.dynamic?.status });
    }
  }
  for (const id of actualTargets.keys()) {
    if (!contract.targets[id]) violations.push({ kind: "unexpected-target", target: id });
  }

  const rows = new Map(expected.map((row) => [row.id, row]));
  for (const [id, want] of Object.entries(contract.cases)) {
    const actual = rows.get(id);
    if (!actual) {
      violations.push({ kind: "missing-case", case: id, target: want.target, model: want.model });
      continue;
    }
    if (actual.target !== want.target) violations.push({ kind: "case-target-mismatch", case: id, expected: want.target, actual: actual.target });
    if ((actual.model ?? "modeled") !== want.model) violations.push({ kind: "case-model-mismatch", case: id, expected: want.model, actual: actual.model ?? "modeled" });
  }
  for (const id of rows.keys()) {
    if (!contract.cases[id]) violations.push({ kind: "unexpected-case", case: id });
  }
  if (rows.size !== Object.keys(contract.cases).length) {
    violations.push({ kind: "case-count-mismatch", expected: Object.keys(contract.cases).length, actual: rows.size });
  }
  if (contract.mutation?.required && !report.mutation) violations.push({ kind: "missing-required-mutation" });
  if (contract.mutation?.target && !contract.targets[contract.mutation.target]) {
    violations.push({ kind: "missing-mutation-target", target: contract.mutation.target });
  }
  if (!contract.proof?.target || !contract.proof?.theorem) violations.push({ kind: "missing-proof-contract" });
  return violations;
}

function stateProblem(label, state) {
  if (state.state === "ok") return null;
  if (state.state === "timeout") return `${label} timed out`;
  if (state.state === "missing") return `${label} did not report an exit status`;
  return `${label} exited ${state.status}`;
}

function checkArtifacts(outDir, wallSeconds) {
  const report = readJson(path.join(outDir, "dynamic-pilot-report.json"));
  const expectedMetadata = validateExpectedMetadata(readJson(path.join(outDir, "expected.json")));
  const expected = expectedMetadata.rows;
  const correct = parseOutput(path.join(outDir, "correct.stdout"));
  const wrong = parseOutput(path.join(outDir, "wrong.stdout"));
  const correctRun = executionState(outDir, "correct");
  const wrongRun = executionState(outDir, "wrong");
  const dynBuild = executionState(outDir, "dyn-build");
  const proofRun = executionState(outDir, "proof");
  const stats = {
    cases: expected.length,
    agree: 0,
    stuck: 0,
    differ: 0,
    missing: 0,
    precondition_false: 0,
    unexpected_stuck: 0,
    unexpected_completed: 0,
    duplicate: 0,
    malformed: correct.malformed.length,
    input_mismatch: 0,
  };
  const differences = [];
  const caseResults = [];
  const perTarget = new Map();
  const targetInfo = new Map((report.targets ?? []).map((target) => [target.target, target]));

  for (const c of expected) {
    const model = c.model ?? report.expected_evidence?.cases?.[c.id]?.model ?? "modeled";
    const row = correct.rows.get(c.id);
    const rowInfo = classifyDynamicRow(row, c);
    const kind = rowInfo.kind;
    const t = perTarget.get(c.target) ?? { attempted: 0, compared: 0, agree: 0, stuck: 0, differ: 0, missing: 0, precondition_false: 0 };
    perTarget.set(c.target, t);
    t.attempted++;
    let classification;
    if (kind === "missing") {
      stats.missing++;
      t.missing++;
      classification = "missing";
      differences.push({ id: c.id, kind, problem: "missing dynamic Lean output" });
    } else if (kind === "duplicate") {
      stats.duplicate++;
      classification = "duplicate";
      differences.push({ id: c.id, kind, problem: "duplicate dynamic Lean output row" });
    } else if (kind === "malformed") {
      if (row?.grammar !== false) stats.malformed++;
      classification = kind;
      differences.push({ id: c.id, kind, problem: rowInfo.problem ?? "malformed dynamic Lean output row" });
    } else if (kind === "input-mismatch") {
      stats.input_mismatch++;
      classification = kind;
      differences.push({ id: c.id, kind, problem: "dynamic Lean output echoed different inputs", lean_inputs: rowInfo.inputs, expected_inputs: c.inputs });
    } else if (kind === "precondition-false") {
      stats.precondition_false++;
      t.precondition_false++;
      classification = kind;
      differences.push({ id: c.id, kind, problem: "dynamic precondition false" });
    } else if (kind === "unmodeled") {
      stats.stuck++;
      t.stuck++;
      if (model === "unmodeled") {
        classification = "expected-unmodeled";
      } else {
        stats.unexpected_stuck++;
        classification = "unexpected-unmodeled";
        differences.push({ id: c.id, kind: classification, problem: "dynamic model stopped on a case the fixture expects to be modeled" });
      }
    } else if (model === "unmodeled") {
      stats.unexpected_completed++;
      classification = "unexpected-completed";
      differences.push({ id: c.id, kind: classification, problem: "dynamic model completed a case the fixture expects to be unmodeled" });
    } else if (sameBehavior(rowInfo.outcome, c.expectedOutcome)) {
      stats.agree++;
      t.agree++;
      t.compared++;
      classification = "agree";
    } else {
      stats.differ++;
      t.differ++;
      t.compared++;
      classification = "behavior-difference";
      differences.push({ id: c.id, kind: classification, lean: row.out, node: c.expected });
    }
    caseResults.push({ id: c.id, target: c.target, model, correct_kind: kind, classification, node: c.expected, correct_dynamic: row?.out ?? "missing" });
  }

  const correctIds = expected.map((c) => c.id);
  const correctRows = rowCoverage(correct.rows, correctIds);
  const mutation = report.mutation ?? {};
  const mutationExpected = mutation.target ? expected.filter((x) => x.target === mutation.target) : [];
  const wrongIds = mutationExpected.map((c) => c.id);
  const wrongRows = rowCoverage(wrong.rows, wrongIds);
  const correctModules = [...new Set(expected.map((c) => c.module ?? targetInfo.get(c.target)?.module).filter(Boolean))];
  const correctBuilds = Object.fromEntries(correctModules.map((name) => [name, executionState(outDir, `${name}.build`)]));
  const wrongBuild = mutation.module ? executionState(outDir, `${mutation.module}Wrong.build`) : { status: null, state: "missing" };

  if (mutation.status === "generated") {
    const rows = [];
    const differenceCases = [];
    const invalidCases = [];
    for (const c of mutationExpected) {
      const model = c.model ?? report.expected_evidence?.cases?.[c.id]?.model ?? "modeled";
      const good = correct.rows.get(c.id);
      const bad = wrong.rows.get(c.id);
      const correctInfo = classifyDynamicRow(good, c);
      const wrongInfo = classifyDynamicRow(bad, c);
      const correctKind = correctInfo.kind;
      const wrongKind = wrongInfo.kind;
      const baselineUsable = model === "modeled" && correctKind === "completed" && sameBehavior(correctInfo.outcome, c.expectedOutcome);
      let classification;
      if (model === "unmodeled") classification = "expected-unmodeled-excluded";
      else if (!baselineUsable) classification = "baseline-unusable";
      else if (wrongKind !== "completed") classification = wrongKind;
      else if (sameBehavior(wrongInfo.outcome, c.expectedOutcome)) classification = "same-behavior";
      else classification = "difference";
      if (classification === "difference") differenceCases.push(c.id);
      if (model === "modeled" && (classification !== "difference" && classification !== "same-behavior")) invalidCases.push({ id: c.id, classification });
      rows.push({
        id: c.id,
        model,
        baseline: correctKind,
        wrong: wrongKind,
        classification,
        node: c.expected,
        correct_dynamic: good?.out ?? "missing",
        wrong_dynamic: bad?.out ?? "missing",
      });
    }
    const invalidCorrectRows = caseResults.filter((row) => ["malformed", "input-mismatch"].includes(row.correct_kind)).map((row) => row.id);
    const invalidWrongRows = rows.filter((row) => ["malformed", "input-mismatch"].includes(row.wrong)).map((row) => row.id);
    const buildsOk = dynBuild.state === "ok" && [...Object.values(correctBuilds), wrongBuild].every((x) => x.state === "ok");
    const executionsOk = correctRun.state === "ok" && wrongRun.state === "ok";
    const rowsOk = correctRows.ok && wrongRows.ok && !correct.malformed.length && !wrong.malformed.length && !invalidCorrectRows.length && !invalidWrongRows.length;
    const modeledCoverageOk = invalidCases.length === 0;
    const complete = expectedMetadata.errors.length === 0 && buildsOk && executionsOk && rowsOk && modeledCoverageOk && mutationExpected.length > 0;
    mutation.detected = complete && differenceCases.length > 0;
    mutation.detected_cases = complete ? differenceCases : [];
    mutation.rejected_difference_cases = complete ? [] : differenceCases;
    mutation.control = {
      complete,
      builds_ok: buildsOk,
      executions_ok: executionsOk,
      rows_ok: rowsOk,
      modeled_coverage_ok: modeledCoverageOk,
      invalid_cases: invalidCases,
      invalid_correct_rows: invalidCorrectRows,
      invalid_wrong_rows: invalidWrongRows,
      dyn_build: dynBuild,
      correct_module_builds: correctBuilds,
      wrong_module_build: wrongBuild,
      correct_execution: correctRun,
      wrong_execution: wrongRun,
      correct_rows: correctRows,
      wrong_rows: wrongRows,
    };
    mutation.rows = rows;
    mutation.classification_counts = rows.reduce((counts, row) => ({ ...counts, [row.classification]: (counts[row.classification] ?? 0) + 1 }), {});
    mutation.detected_examples = mutation.detected_cases.slice(0, 5).map((id) => {
      const row = rows.find((x) => x.id === id);
      return { id, node: row?.node, correct_dynamic: row?.correct_dynamic, wrong_dynamic: row?.wrong_dynamic };
    });
    mutation.independent_check = "Node-versus-dynamic-Lean differential; no typed-to-dynamic bridge exists for this refused target";
  }

  const proofContract = report.expected_evidence?.proof;
  const proofText = `${textOf(outDir, "proof.stdout")}\n${textOf(outDir, "proof.stderr")}`;
  const proofChecked = proofRun.state === "ok" && !/error|sorry/.test(proofText);
  const theorem = proofContract?.theorem ?? "toFloat_number_dynamic";
  for (const target of report.targets) {
    const c = perTarget.get(target.target);
    if (c?.attempted) {
      target.dynamic.differential = { status: "compared", ...c };
      target.evidence.dynamic_differential = c.differ ? "differences-found" : c.agree ? "checked: Node and dynamic Lean agree on modeled cases; stuck cases are unmodeled, not agreement" : "run: every modeled case stopped in the dynamic semantics";
    }
    if (target.target === proofContract?.target) {
      if (proofChecked) {
        target.evidence.dynamic_proof = `checked: theorem ${theorem} proves the numeric branch in Dyn.M`;
        target.dynamic.proof = { status: "checked", theorem, kind: "dynamic-only" };
      } else {
        target.evidence.dynamic_proof = `failed: theorem ${theorem} did not check`;
        target.dynamic.proof = { status: "failed", theorem, kind: "dynamic-only" };
      }
    } else if (!target.dynamic.proof) {
      target.dynamic.proof = { status: "not-available", reason: "no dynamic theorem is written for this target in the narrow pilot" };
    }
    target.evidence.typed_dynamic_bridge ??= "not-available: no typed view exists for this target";
  }

  const contractViolations = validateEvidenceContract(report, expected);
  const coverage = {
    targets: report.targets.length,
    typed_refusals: report.targets.filter((t) => t.typed.status === "refused").length,
    typed_union_refusals: report.targets.filter((t) => t.typed.code === "type-union").length,
    typed_translated_unexpectedly: report.targets.filter((t) => t.typed.status === "translated").length,
    dynamic_translated: report.targets.filter((t) => t.dynamic.status === "translated").length,
    dynamic_unsupported: report.targets.filter((t) => t.dynamic.status === "unsupported").length,
    dynamic_errors: report.targets.filter((t) => t.dynamic.status === "error").length,
    node_compared: report.targets.filter((t) => t.dynamic.differential?.compared > 0).length,
    dynamic_proofs: report.targets.filter((t) => t.dynamic.proof?.status === "checked").length,
    typed_dynamic_bridges: report.targets.filter((t) => t.evidence.typed_dynamic_bridge?.startsWith("checked")).length,
    differential: stats,
  };
  const problems = [];
  if (expectedMetadata.errors.length) problems.push("the expected case metadata is empty, duplicated, or malformed");
  if (contractViolations.length) problems.push("the fixture evidence contract was not preserved");
  if (!correctRows.ok || correct.malformed.length || stats.malformed || stats.input_mismatch) problems.push("the correct dynamic comparison rows are missing, duplicated, malformed, or unexpected");
  if (mutation.status === "generated" && (!wrongRows.ok || wrong.malformed.length || mutation.control?.invalid_wrong_rows?.length)) problems.push("the wrong dynamic comparison rows are missing, duplicated, malformed, or unexpected");
  for (const [label, state] of [["Dyn.lean build", dynBuild], ["the correct dynamic comparison", correctRun], ["the wrong dynamic comparison", wrongRun], ["the dynamic-only proof", proofRun]]) {
    const problem = stateProblem(label, state);
    if (problem) problems.push(problem);
  }
  for (const [name, state] of Object.entries(correctBuilds)) {
    const problem = stateProblem(`the ${name} module build`, state);
    if (problem) problems.push(problem);
  }
  if (mutation.status === "generated") {
    const problem = stateProblem(`the ${mutation.module}Wrong module build`, wrongBuild);
    if (problem) problems.push(problem);
  }
  if (coverage.typed_translated_unexpectedly) problems.push("a pilot target is no longer a typed-path refusal");
  if (stats.differ) problems.push("the correct dynamic view has genuine disagreements with Node");
  if (stats.missing) problems.push("the correct dynamic comparison is missing expected case rows");
  if (stats.precondition_false) problems.push("a dynamic precondition is false or changed");
  if (stats.input_mismatch) problems.push("a dynamic comparison row echoed the wrong inputs");
  if (stats.unexpected_stuck) problems.push("a fixture case expected to be modeled became stuck");
  if (stats.unexpected_completed) problems.push("a fixture case expected to be unmodeled completed");
  if (report.expected_evidence?.mutation?.required && mutation.status !== "generated") problems.push("the required wrong lowering was not generated");
  if (mutation.status === "generated" && !mutation.detected) {
    problems.push(mutation.control?.complete ? "the intentionally wrong lowering was not detected" : "the wrong-lowering control did not produce complete valid comparison evidence");
  }
  if (!proofChecked) problems.push("the dynamic-only proof did not check");
  if (!coverage.dynamic_unsupported) problems.push("the unsupported sliceString fixture did not produce dynamic unsupported diagnostics");
  if (!coverage.dynamic_errors) problems.push("the missing-target fixture did not produce error handling evidence");
  if (report.errors.length) problems.push("evidence generation reported an infrastructure error");

  report.status = problems.length ? "failed" : "passed";
  report.problems = problems;
  report.coverage = coverage;
  report.contract_violations = contractViolations;
  report.metadata_errors = expectedMetadata.errors;
  report.case_results = caseResults;
  report.differences = differences.slice(0, 20);
  report.proof = {
    status: proofChecked ? "checked" : "failed",
    theorem,
    kind: "dynamic-only proof about Dyn.M, not a typed-to-dynamic bridge",
    exit_status: proofRun.status,
    diagnostics: proofText.trim().split("\n").filter(Boolean).slice(0, 12),
  };
  report.infrastructure = {
    dyn_build: dynBuild,
    correct: correctRun,
    wrong: wrongRun,
    proof: proofRun,
    correct_module_builds: correctBuilds,
    wrong_module_build: wrongBuild,
    correct_rows: correctRows,
    wrong_rows: wrongRows,
    correct_stderr_tail: textOf(outDir, "correct.stderr").trim().split("\n").slice(-8),
    wrong_stderr_tail: textOf(outDir, "wrong.stderr").trim().split("\n").slice(-8),
  };
  if (wallSeconds !== undefined) {
    report.wall_seconds = Number(wallSeconds.toFixed(6));
    report.timing_scope = "inside the pilot harness only; excludes Node process startup, checkout, dependency installation, and workflow orchestration";
  }
  writeJson(path.join(outDir, "dynamic-pilot-report.json"), report);
  return report;
}

export function runDocker(image, outDir, resources) {
  const container = `proofci-dynamic-union-${randomUUID()}`;
  const args = [
    "run", "--rm", "--name", container, "--network", "none",
    "--cpus", resources.dockerCpus, "--memory", resources.dockerMemory,
    "--cap-drop", "ALL", "--security-opt", "no-new-privileges", "--read-only",
    "--tmpfs", "/tmp:exec,mode=1777",
    "-v", `${repoRoot}:/src:ro`, "-v", `${path.resolve(outDir)}:/pilot`,
    "-e", `PILOT_LEAN_TIMEOUT=${resources.leanTimeoutSeconds}`,
    "--entrypoint", "/bin/sh", image, "/src/typescript/dynamic-union-pilot-lean.sh", "/pilot",
  ];
  return new Promise((resolve) => {
    const started = performance.now();
    const child = spawn("docker", args, { stdio: ["ignore", "pipe", "pipe"] });
    let stdout = "";
    let stderr = "";
    let spawnError;
    let timedOut = false;
    let cleanup;
    let settled = false;
    child.stdout.on("data", (chunk) => { stdout += chunk; });
    child.stderr.on("data", (chunk) => { stderr += chunk; });
    const timer = setTimeout(() => {
      timedOut = true;
      child.kill("SIGTERM");
      const stopped = spawnSync("docker", ["rm", "-f", container], { encoding: "utf8", timeout: 10000 });
      cleanup = { status: stopped.status, error: stopped.error?.message };
      child.kill("SIGKILL");
    }, resources.dockerTimeoutSeconds * 1000);
    child.on("error", (error) => { spawnError = error; });
    child.on("close", (status, signal) => {
      if (settled) return;
      settled = true;
      clearTimeout(timer);
      const seconds = (performance.now() - started) / 1000;
      fs.writeFileSync(path.join(outDir, "docker.stdout"), stdout);
      fs.writeFileSync(path.join(outDir, "docker.stderr"), stderr);
      resolve({
        image,
        status: timedOut ? null : status,
        signal,
        timed_out: timedOut,
        error: spawnError?.message ?? (timedOut ? `Docker exceeded ${resources.dockerTimeoutSeconds} seconds` : undefined),
        seconds,
        container,
        ...(cleanup ? { cleanup } : {}),
      });
    });
  });
}

function disabledReport(outDir, wallSeconds) {
  prepareOutDir(outDir);
  const report = {
    version: 1,
    enabled: false,
    authoritative: false,
    status: "disabled",
    reason: "dynamic union pilot was not opted in; no typed, dynamic, Node, Docker or Lean work ran",
    coverage: { targets: 0, typed_refusals: 0, typed_union_refusals: 0, typed_translated_unexpectedly: 0, dynamic_translated: 0, dynamic_unsupported: 0, dynamic_errors: 0, node_compared: 0, dynamic_proofs: 0, typed_dynamic_bridges: 0, differential: { cases: 0, agree: 0, stuck: 0, differ: 0, missing: 0, precondition_false: 0 } },
    wall_seconds: Number(wallSeconds.toFixed(6)),
    timing_scope: "disabled harness report generation only; excludes Node process startup, checkout, dependency installation, and workflow orchestration",
  };
  writeJson(path.join(outDir, "dynamic-pilot-report.json"), report);
  return report;
}

function parseArgs(argv) {
  const out = { command: argv[0] ?? "run" };
  for (let i = 1; i < argv.length; i++) {
    const a = argv[i];
    if (a === "--out") out.out = argv[++i];
    else if (a === "--image") out.image = argv[++i];
    else if (a === "--disabled") out.disabled = true;
    else if (a === "--wall") out.wall = Number(argv[++i]);
    else throw new Error(`unknown argument ${a}`);
  }
  return out;
}

export async function main(argv = process.argv.slice(2)) {
  if (argv[0] === "eval-node") {
    evalNodePayload(argv[1]);
    return 0;
  }
  const args = parseArgs(argv);
  const outDir = path.resolve(args.out ?? defaultOut);
  if (args.command === "generate") {
    const configPath = defaultConfig;
    const report = makeArtifacts(readJson(configPath), path.dirname(configPath), outDir);
    console.log(JSON.stringify({ status: report.status, cases: report.cases, out: outDir }));
    return 0;
  }
  if (args.command === "check") {
    const report = checkArtifacts(outDir, args.wall);
    console.log(JSON.stringify({ status: report.status, coverage: report.coverage, problems: report.problems }, null, 2));
    return report.status === "passed" ? 0 : 1;
  }
  if (args.command === "run") {
    const started = performance.now();
    if (args.disabled) {
      const report = disabledReport(outDir, (performance.now() - started) / 1000);
      console.log(JSON.stringify(report));
      return 0;
    }
    if (!args.image) throw new Error("run needs --image");
    const configPath = defaultConfig;
    const config = readJson(configPath);
    makeArtifacts(config, path.dirname(configPath), outDir);
    const docker = await runDocker(args.image, outDir, config.resources);
    const wall = (performance.now() - started) / 1000;
    const report = checkArtifacts(outDir, wall);
    if (docker.timed_out) report.problems.push("the Docker run timed out");
    else if (docker.error || docker.status !== 0) report.problems.push(`the Docker run did not complete successfully${docker.error ? `: ${docker.error}` : ` (exit ${docker.status})`}`);
    report.status = report.problems.length ? "failed" : "passed";
    report.docker = docker;
    writeJson(path.join(outDir, "dynamic-pilot-report.json"), report);
    console.log(JSON.stringify({ status: report.status, wall_seconds: report.wall_seconds, coverage: report.coverage, problems: report.problems, docker }, null, 2));
    return report.status === "passed" && docker.status === 0 && !docker.timed_out ? 0 : 1;
  }
  throw new Error(`unknown command ${args.command}`);
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  try { process.exit(await main()); } catch (error) { console.error(error.stack ?? error); process.exit(2); }
}
