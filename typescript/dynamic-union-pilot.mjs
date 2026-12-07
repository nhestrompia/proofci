// Opt-in advisory pilot for pure TypeScript functions whose untagged unions the
// production typed translator refuses. It reports dynamic evidence only as
// dynamic evidence: a Node/dynamic-Lean differential or a proof about Dyn.M is
// never called a typed-to-dynamic bridge.
import fs from "node:fs";
import path from "node:path";
import { spawnSync } from "node:child_process";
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
  if (x && typeof x === "object" && !Array.isArray(x)) {
    if (Object.hasOwn(x, "undefined")) return undefined;
    if (Object.hasOwn(x, "null")) return null;
    if (Object.hasOwn(x, "string")) return x.string;
    if (Object.hasOwn(x, "boolean")) return x.boolean;
    if (Object.hasOwn(x, "number")) {
      const n = x.number;
      if (n === "NaN") return NaN;
      if (n === "Infinity") return Infinity;
      if (n === "-Infinity") return -Infinity;
      if (typeof n === "number") return n;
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

function prepareOutDir(outDir) {
  const marker = path.join(outDir, ".dynamic-union-pilot-out");
  if (fs.existsSync(outDir)) {
    if (!fs.statSync(outDir).isDirectory()) throw new Error(`pilot output path is not a directory: ${outDir}`);
    if (fs.existsSync(marker)) fs.rmSync(outDir, { recursive: true, force: true });
    else if (fs.readdirSync(outDir).length) {
      throw new Error(`pilot output directory is not empty and was not created by this harness: ${outDir}`);
    }
  }
  fs.mkdirSync(outDir, { recursive: true });
  fs.writeFileSync(marker, "created by typescript/dynamic-union-pilot.mjs\n");
}

function makeArtifacts(config, configDir, outDir) {
  prepareOutDir(outDir);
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
      const expected = new Map(JSON.parse(child.stdout).map((x) => [x.id, x.expected]));
      for (const job of pendingNode) {
        allCases.push({
          id: job.id,
          target: job.target,
          module: job.module,
          function: job.function,
          args: job.encodedArgs.map(decodeValue),
          expected: expected.get(job.id),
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
        mutationOut = { status: "generated", target: mutation.target, note: mutation.note, artifact: `${mutation.module}Wrong.lean` };
      }
    }
  }

  writeJson(path.join(outDir, "expected.json"), allCases.map(({ id, target, expected }) => ({ id, target, expected })));
  const report = {
    version: 1,
    enabled: true,
    authoritative: false,
    evidence_note: "dynamic-proof and dynamic-differential are evidence about spike/dynamic's Dyn.M semantics only; typed-dynamic-bridge is reported separately and is never inferred when the typed path refused a target",
    resources: config.resources,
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
  if (!fs.existsSync(file)) return new Map();
  const out = new Map();
  for (const line of fs.readFileSync(file, "utf8").split("\n")) {
    if (!line.includes("#")) continue;
    const [id, pre, ...rest] = line.split(" ");
    out.set(id, { pre, out: rest.join(" ") });
  }
  return out;
}
function statusOf(outDir, name) {
  const file = path.join(outDir, `${name}.status`);
  return fs.existsSync(file) ? Number(fs.readFileSync(file, "utf8").trim()) : null;
}
function textOf(outDir, name) {
  const file = path.join(outDir, name);
  return fs.existsSync(file) ? fs.readFileSync(file, "utf8") : "";
}

function checkArtifacts(outDir, wallSeconds) {
  const report = readJson(path.join(outDir, "dynamic-pilot-report.json"));
  const expected = readJson(path.join(outDir, "expected.json"));
  const correct = parseOutput(path.join(outDir, "correct.stdout"));
  const wrong = parseOutput(path.join(outDir, "wrong.stdout"));
  const stats = { cases: expected.length, agree: 0, stuck: 0, differ: 0, missing: 0, precondition_false: 0 };
  const differences = [];
  const perTarget = new Map();

  for (const c of expected) {
    const got = correct.get(c.id);
    const t = perTarget.get(c.target) ?? { compared: 0, agree: 0, stuck: 0, differ: 0 };
    perTarget.set(c.target, t);
    t.compared++;
    if (!got) { stats.missing++; t.differ++; differences.push({ id: c.id, problem: "missing dynamic Lean output" }); continue; }
    if (got.pre !== "true") { stats.precondition_false++; differences.push({ id: c.id, problem: "dynamic precondition false" }); continue; }
    if (got.out === "stuck") { stats.stuck++; t.stuck++; continue; }
    const agrees = got.out === c.expected || (got.out.startsWith("throw") && c.expected.startsWith("throw"));
    if (agrees) { stats.agree++; t.agree++; }
    else { stats.differ++; t.differ++; differences.push({ id: c.id, lean: got.out, node: c.expected }); }
  }

  const mutation = report.mutation ?? {};
  if (mutation.status === "generated") {
    const detectedCases = [];
    for (const c of expected.filter((x) => x.target === mutation.target)) {
      const good = correct.get(c.id);
      const bad = wrong.get(c.id);
      const correctAgrees = good?.out === c.expected || (good?.out.startsWith("throw") && c.expected.startsWith("throw"));
      if (correctAgrees && (!bad || bad.out !== c.expected)) detectedCases.push(c.id);
    }
    mutation.detected = detectedCases.length > 0;
    mutation.detected_cases = detectedCases;
    mutation.detected_examples = detectedCases.slice(0, 5).map((id) => {
      const c = expected.find((x) => x.id === id);
      return { id, node: c?.expected, correct_dynamic: correct.get(id)?.out, wrong_dynamic: wrong.get(id)?.out ?? "missing" };
    });
    mutation.independent_check = "Node-versus-dynamic-Lean differential; no typed-to-dynamic bridge exists for this refused target";
  }

  const proofStatus = statusOf(outDir, "proof");
  const proofText = `${textOf(outDir, "proof.stdout")}\n${textOf(outDir, "proof.stderr")}`;
  const proofChecked = proofStatus === 0 && !/error|sorry/.test(proofText);
  const proofTarget = "src/number.ts::toFloat";
  for (const target of report.targets) {
    const c = perTarget.get(target.target);
    if (c?.compared) {
      target.dynamic.differential = { status: "compared", ...c };
      target.evidence.dynamic_differential = c.differ ? "differences-found" : c.agree ? "checked: Node and dynamic Lean agree on modeled cases; stuck cases are unmodeled, not agreement" : "run: every modeled case stopped in the dynamic semantics";
    }
    if (target.target === proofTarget) {
      if (proofChecked) {
        target.evidence.dynamic_proof = "checked: theorem toFloat_number_dynamic proves the numeric branch in Dyn.M";
        target.dynamic.proof = { status: "checked", theorem: "toFloat_number_dynamic", kind: "dynamic-only" };
      } else {
        target.evidence.dynamic_proof = "failed: theorem toFloat_number_dynamic did not check";
        target.dynamic.proof = { status: "failed", theorem: "toFloat_number_dynamic", kind: "dynamic-only" };
      }
    } else if (!target.dynamic.proof) {
      target.dynamic.proof = { status: "not-available", reason: "no dynamic theorem is written for this target in the narrow pilot" };
    }
    target.evidence.typed_dynamic_bridge ??= "not-available: no typed view exists for this target";
  }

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
  if (coverage.typed_translated_unexpectedly) problems.push("a pilot target is no longer a typed-path refusal");
  if (stats.differ || stats.missing || stats.precondition_false) problems.push("the correct dynamic view differs from Node or did not run");
  if (mutation.status === "generated" && !mutation.detected) problems.push("the intentionally wrong lowering was not detected");
  if (!proofChecked) problems.push("the dynamic-only proof did not check");
  if (!coverage.dynamic_unsupported) problems.push("the unsupported sliceString fixture did not produce dynamic unsupported diagnostics");
  if (!coverage.dynamic_errors) problems.push("the missing-target fixture did not produce error handling evidence");
  if (statusOf(outDir, "dyn-build") !== 0) problems.push("Dyn.lean did not build");
  if (statusOf(outDir, "correct") !== 0) problems.push("the correct dynamic comparison did not complete");
  if (report.errors.length) problems.push("evidence generation reported an infrastructure error");

  report.status = problems.length ? "failed" : "passed";
  report.problems = problems;
  report.coverage = coverage;
  report.differences = differences.slice(0, 20);
  report.proof = {
    status: proofChecked ? "checked" : "failed",
    theorem: "toFloat_number_dynamic",
    kind: "dynamic-only proof about Dyn.M, not a typed-to-dynamic bridge",
    exit_status: proofStatus,
    diagnostics: proofText.trim().split("\n").filter(Boolean).slice(0, 12),
  };
  report.infrastructure = {
    dyn_build_status: statusOf(outDir, "dyn-build"),
    correct_status: statusOf(outDir, "correct"),
    wrong_status: statusOf(outDir, "wrong"),
    proof_status: proofStatus,
    correct_stderr_tail: textOf(outDir, "correct.stderr").trim().split("\n").slice(-8),
    wrong_stderr_tail: textOf(outDir, "wrong.stderr").trim().split("\n").slice(-8),
  };
  if (wallSeconds !== undefined) report.wall_seconds = Number(wallSeconds.toFixed(6));
  writeJson(path.join(outDir, "dynamic-pilot-report.json"), report);
  return report;
}

function runDocker(image, outDir, resources) {
  const args = [
    "run", "--rm", "--network", "none",
    "--cpus", resources.dockerCpus, "--memory", resources.dockerMemory,
    "--cap-drop", "ALL", "--security-opt", "no-new-privileges", "--read-only",
    "--tmpfs", "/tmp:exec,mode=1777",
    "-v", `${repoRoot}:/src:ro`, "-v", `${path.resolve(outDir)}:/pilot`,
    "-e", `PILOT_LEAN_TIMEOUT=${resources.leanTimeoutSeconds}`,
    "--entrypoint", "/bin/sh", image, "/src/typescript/dynamic-union-pilot-lean.sh", "/pilot",
  ];
  const started = performance.now();
  const result = spawnSync("docker", args, { encoding: "utf8", timeout: resources.dockerTimeoutSeconds * 1000 });
  const seconds = (performance.now() - started) / 1000;
  fs.writeFileSync(path.join(outDir, "docker.stdout"), result.stdout ?? "");
  fs.writeFileSync(path.join(outDir, "docker.stderr"), result.stderr ?? "");
  return { image, status: result.status, error: result.error?.message, seconds };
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

export function main(argv = process.argv.slice(2)) {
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
    const docker = runDocker(args.image, outDir, config.resources);
    const wall = (performance.now() - started) / 1000;
    const report = checkArtifacts(outDir, wall);
    report.docker = docker;
    writeJson(path.join(outDir, "dynamic-pilot-report.json"), report);
    console.log(JSON.stringify({ status: report.status, wall_seconds: report.wall_seconds, coverage: report.coverage, problems: report.problems, docker }, null, 2));
    return report.status === "passed" && docker.status === 0 ? 0 : 1;
  }
  throw new Error(`unknown command ${args.command}`);
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  try { process.exit(main()); } catch (error) { console.error(error.stack ?? error); process.exit(2); }
}
