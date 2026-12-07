// Builds the pinned Test262 conformance probe. The only semantic implementation
// used here is ProofCI's real `spike/core/lower.mjs`; this file only packs fixed
// inputs and independently pinned expectations around it.
import { mkdirSync, readFileSync, writeFileSync } from "node:fs";
import { join } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";

export const MARKER = "PROOFCI_T262 ";
export const CASES_FILE = fileURLToPath(new URL("./cases.json", import.meta.url));
export const DEFAULT_LOWER = fileURLToPath(new URL("../../spike/core/lower.mjs", import.meta.url));

export const OPERATIONS = {
  add: { arity: 2, source: "export function add(a: number, b: number): number { return a + b; }", shape: ".bin .add" },
  sub: { arity: 2, source: "export function sub(a: number, b: number): number { return a - b; }", shape: ".bin .sub" },
  mul: { arity: 2, source: "export function mul(a: number, b: number): number { return a * b; }", shape: ".bin .mul" },
  div: { arity: 2, source: "export function div(a: number, b: number): number { return a / b; }", shape: ".bin .div" },
  eq: { arity: 2, source: "export function eq(a: Value, b: Value): boolean { return a === b; }", shape: ".bin .eq" },
  coalesce: { arity: 2, source: "export function coalesce(a: Value, b: Value): Value { return a ?? b; }", shape: ".coalesce" },
  logicalAnd: { arity: 2, source: "export function logicalAnd(a: Value, b: Value): Value { return a && b; }", shape: ".and" },
  logicalOr: { arity: 2, source: "export function logicalOr(a: Value, b: Value): Value { return a || b; }", shape: ".or" },
  logicalNot: { arity: 1, source: "export function logicalNot(a: Value): boolean { return !a; }", shape: ".not" },
  numberFromString: { arity: 1, source: "export function numberFromString(a: string): number { return Number(a); }", shape: ".prim .toNum" },
  numberFromBoolean: { arity: 1, source: "export function numberFromBoolean(a: boolean): number { return Number(a); }", shape: ".prim .toNum" },
};

export const CONTROLS = [
  { id: "negative-control", verdict: "differ" },
  { id: "samevalue-nan-control", verdict: "pass" },
  { id: "samevalue-zero-sign-control", verdict: "differ" },
  { id: "unsupported-wrong-value-control", verdict: "wrong-value" },
  { id: "unsupported-stuck-required-typeerror-observed-control", verdict: "unexpected-core-thrown-typeerror" },
  { id: "unsupported-typeerror-required-stuck-observed-control", verdict: "unexpected-core-stuck" },
  { id: "unsupported-typeerror-required-other-observed-control", verdict: "unexpected-core-thrown-string" },
];

export function operationsSource() {
  return `type Value = number | string | boolean | null | undefined | bigint;\n${Object.values(OPERATIONS).map(op => op.source).join("\n")}\n`;
}

export function loadManifest(file = CASES_FILE) {
  return JSON.parse(readFileSync(file, "utf8"));
}

const HEX64 = /^0x[0-9a-f]{16}$/;
const CATEGORIES = ["numeric", "equality", "nullish", "logical", "coercion"];
const CORE_OUTCOMES = ["stuck", "thrown-typeerror"];

function validateValue(value, where, errors, { input = false } = {}) {
  if (!value || typeof value !== "object") errors.push(`${where}: missing value`);
  else if (value.type === "number") {
    if (!input && value.nan === true) {
      if ("bits" in value) errors.push(`${where}: NaN is semantic SameValue data, not a pinned payload`);
      if (value.js !== "NaN") errors.push(`${where}: semantic NaN needs js exactly "NaN"`);
    } else if (!HEX64.test(value.bits ?? "")) errors.push(`${where}: number needs exact lowercase binary64 bits`);
  } else if (value.type === "bigint") {
    if (!/^-?[0-9]+$/.test(value.value ?? "")) errors.push(`${where}: bigint needs a decimal string`);
  } else if (value.type === "boolean") {
    if (typeof value.value !== "boolean") errors.push(`${where}: boolean needs a boolean`);
  } else if (value.type === "string") {
    if (typeof value.value !== "string") errors.push(`${where}: string needs a string`);
  } else if (!["null", "undefined"].includes(value.type)) errors.push(`${where}: unknown type ${value.type}`);
}

export function validateManifest(manifest) {
  const errors = [];
  if (!/^[0-9a-f]{40}$/.test(manifest.test262?.revision ?? "")) errors.push("test262.revision must be a full commit SHA");
  if (manifest.test262?.license !== "LICENSE-test262") errors.push("test262 license file must be named");
  if (typeof manifest.extraction !== "string" || !manifest.extraction) errors.push("extraction scope must be described");
  const rows = manifest.rows;
  if (!Array.isArray(rows)) errors.push("rows must be an array");
  const ids = new Set(), categories = new Set();
  let supported = 0, unsupported = 0;
  for (const row of rows ?? []) {
    if (!row.id || ids.has(row.id)) errors.push(`duplicate or missing row id ${row.id}`);
    ids.add(row.id);
    categories.add(row.category);
    if (!CATEGORIES.includes(row.category)) errors.push(`${row.id}: unknown category`);
    if (!manifest.sources?.[row.source]?.copyright) errors.push(`${row.id}: source has no copyright attribution`);
    if (!row.reference) errors.push(`${row.id}: missing upstream CHECK/assertion reference`);
    if (!row.assertion) errors.push(`${row.id}: missing upstream assertion text`);
    const op = OPERATIONS[row.function];
    if (!op) errors.push(`${row.id}: unknown operation ${row.function}`);
    else if ((row.args ?? []).length !== op.arity) errors.push(`${row.id}: wrong arity for ${row.function}`);
    for (const [i, arg] of (row.args ?? []).entries()) validateValue(arg, `${row.id} argument ${i}`, errors, { input: true });
    validateValue(row.expected, `${row.id} expected`, errors);
    if (row.status === "supported") {
      supported++;
      if (row.unsupported !== undefined) errors.push(`${row.id}: supported row cannot carry unsupported classification`);
    } else if (row.status === "unsupported") {
      unsupported++;
      const detail = row.unsupported;
      if (!detail || typeof detail !== "object") errors.push(`${row.id}: unsupported row needs explicit classification`);
      else {
        if (typeof detail.languageExclusion !== "string" || !detail.languageExclusion) errors.push(`${row.id}: unsupported row needs its excluded language behaviour`);
        if (!CORE_OUTCOMES.includes(detail.coreOutcome)) errors.push(`${row.id}: unsupported row has unknown Core outcome ${detail.coreOutcome}`);
        if (typeof detail.coreReason !== "string" || !detail.coreReason) errors.push(`${row.id}: unsupported row needs the reason for its Core outcome`);
      }
    } else errors.push(`${row.id}: unknown status ${row.status}`);
  }
  if (supported < 25) errors.push(`too few supported rows for a meaningful probe: ${supported}`);
  if (unsupported < 5) errors.push(`too few explicitly unsupported rows: ${unsupported}`);
  for (const category of CATEGORIES) if (!categories.has(category)) errors.push(`missing category ${category}`);
  for (const name of Object.keys(OPERATIONS)) if (!(rows ?? []).some(row => row.function === name && row.status === "supported")) errors.push(`operation ${name} has no supported row`);
  if (errors.length) throw new Error(`invalid Test262 manifest:\n- ${errors.join("\n- ")}`);
  return { supported, unsupported, total: rows.length };
}

export function leanValue(value) {
  switch (value.type) {
    case "number": return value.nan === true ? "(.num F64.nan)" : `(.num (F64.ofBits ${value.bits}))`;
    case "bigint": return `(.big (${value.value}))`;
    case "boolean": return `(.bool ${value.value})`;
    case "string": return `(.str [${Array.from({ length: value.value.length }, (_, i) => value.value.charCodeAt(i)).join(", ")}])`;
    case "null": return ".null";
    case "undefined": return ".undef";
    default: throw new Error(`no Lean encoding for ${value.type}`);
  }
}

function leanRequiredCore(outcome) {
  if (outcome === "stuck") return ".requireStuck";
  if (outcome === "thrown-typeerror") return ".requireThrownTypeError";
  throw new Error(`no Lean encoding for required Core outcome ${outcome}`);
}

const q = JSON.stringify;

export function evaluatorLean(manifest) {
  const lines = [
    "",
    "def sameValue262 : Val → Val → Bool",
    "  | .num x, .num y => if x.isNan then y.isNan else x = y",
    "  | x, y => x = y",
    "",
    "def thrownKind262 (v : Val) : String :=",
    '  if v = typeError then "thrown-typeerror" else "thrown-" ++ className (typeName v)',
    "",
    "def coreOutcome262 : Out Val → String",
    '  | .ok _ _ => "ok"',
    "  | .thrown v _ => thrownKind262 v",
    '  | .stuck => "stuck"',
    "",
    "def emptySt262 : St := { env := fun _ => none, heap := [] }",
    "",
    "inductive RequiredCore262 where",
    "  | requireStuck | requireThrownTypeError",
    "",
    "def requiredOutcomeString : RequiredCore262 → String",
    '  | .requireStuck => "stuck"',
    '  | .requireThrownTypeError => "thrown-typeerror"',
    "",
    "def report262 (label : String) (out : Out Val) (expected : Val) : IO Unit := ",
    "  IO.println (match out with",
    `    | .ok v _ => if sameValue262 v expected then s!"${MARKER}pass {label}" else s!"${MARKER}differ {label}"`,
    `    | _ => s!"${MARKER}{coreOutcome262 out} {label}")`,
    "",
    "def reportUnsupported262 (label : String) (out : Out Val) (expected : Val) (required : RequiredCore262) : IO Unit := ",
    "  let actual := coreOutcome262 out",
    "  IO.println (match out with",
    `    | .ok v _ => if sameValue262 v expected then s!"${MARKER}unexpected-supported {label}" else s!"${MARKER}wrong-value {label}"`,
    `    | _ => if actual = requiredOutcomeString required then s!"${MARKER}unmodeled-{actual} {label}" else s!"${MARKER}unexpected-core-{actual} {label}")`,
    "",
  ];
  for (const row of manifest.rows) {
    const args = row.args.map(leanValue).join(", ");
    const run = `(Core.run 128 Gen.prog Gen.src_ops_${row.function} [${args}] [])`;
    if (row.status === "supported") lines.push(`#eval report262 ${q(row.id)} ${run} ${leanValue(row.expected)}`);
    else lines.push(`#eval reportUnsupported262 ${q(row.id)} ${run} ${leanValue(row.expected)} ${leanRequiredCore(row.unsupported.coreOutcome)}`);
  }
  // Negative control, isolated from every conformance row: this deliberately wrong
  // model of addition subtracts. It must report `differ`, proving the comparison is live.
  lines.push(
    "",
    "def wrongAddControl : Fn := { params := [\"a\", \"b\"], body := [",
    "    .ret (.bin .sub (.var \"a\") (.var \"b\"))] }",
    `#eval report262 "negative-control" (Core.run 128 Gen.prog wrongAddControl [(.num (F64.ofInt 1)), (.num (F64.ofInt 1))] []) (.num (F64.ofInt 2))`,
    '#eval report262 "samevalue-nan-control" (.ok (.num F64.nan) emptySt262) (.num F64.nan)',
    '#eval report262 "samevalue-zero-sign-control" (.ok (.num (F64.ofBits 0x0000000000000000)) emptySt262) (.num (F64.ofBits 0x8000000000000000))',
    '#eval reportUnsupported262 "unsupported-wrong-value-control" (.ok (.num (F64.ofInt 3)) emptySt262) (.num (F64.ofInt 2)) .requireStuck',
    '#eval reportUnsupported262 "unsupported-stuck-required-typeerror-observed-control" (.thrown typeError emptySt262) (.num (F64.ofInt 2)) .requireStuck',
    '#eval reportUnsupported262 "unsupported-typeerror-required-stuck-observed-control" .stuck (.num (F64.ofInt 2)) .requireThrownTypeError',
    '#eval reportUnsupported262 "unsupported-typeerror-required-other-observed-control" (.thrown (.str [120]) emptySt262) (.num (F64.ofInt 2)) .requireThrownTypeError',
  );
  return lines.join("\n") + "\n";
}

export function assertRealLowering(lowered) {
  const missing = Object.entries(OPERATIONS)
    .filter(([, op]) => !lowered.includes(op.shape))
    .map(([name, op]) => `${name} (${op.shape})`);
  if (missing.length) throw new Error(`the real lowering did not emit the operations under test: ${missing.join(", ")}`);
  for (const name of Object.keys(OPERATIONS)) {
    if (!lowered.includes(`def src_ops_${name} : Fn`)) throw new Error(`lowered Core is missing src_ops_${name}`);
  }
}

export async function buildConformance(outDir, { manifest = loadManifest(), lowerPath = process.env.PROOFCI_LOWER || DEFAULT_LOWER } = {}) {
  const counts = validateManifest(manifest);
  const root = join(outDir, "package");
  mkdirSync(join(root, "src"), { recursive: true });
  writeFileSync(join(root, "package.json"), `{"name":"test262-conformance","version":"0.0.0"}\n`);
  writeFileSync(join(root, "src/ops.ts"), operationsSource());
  const { lower } = await import(pathToFileURL(lowerPath).href);
  const targets = Object.keys(OPERATIONS).map(name => `src/ops.ts::${name}`);
  const lowered = lower(root, targets);
  assertRealLowering(lowered.lean);
  const lean = lowered.lean + evaluatorLean(manifest);
  writeFileSync(join(outDir, "Conformance.lean"), lean);
  const rows = manifest.rows.map(({ id, status, category, unsupported }) => ({
    id,
    status,
    category,
    ...(status === "unsupported" ? {
      coreOutcome: unsupported.coreOutcome,
      coreReason: unsupported.coreReason,
      languageExclusion: unsupported.languageExclusion,
    } : {}),
  }));
  writeFileSync(join(outDir, "rows.json"), JSON.stringify({ counts, rows, controls: CONTROLS }, null, 2));
  return { lean, counts, leanFile: join(outDir, "Conformance.lean"), rowsFile: join(outDir, "rows.json") };
}
