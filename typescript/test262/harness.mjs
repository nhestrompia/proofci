// Builds the pinned Test262 conformance probe. The only semantic implementation
// used here is ProofCI's real `spike/core/lower.mjs`; this file only packs fixed
// inputs and independently pinned expected values around it.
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

export function operationsSource() {
  return `type Value = number | string | boolean | null | undefined | bigint;\n${Object.values(OPERATIONS).map(op => op.source).join("\n")}\n`;
}

export function loadManifest(file = CASES_FILE) {
  return JSON.parse(readFileSync(file, "utf8"));
}

const HEX64 = /^0x[0-9a-f]{16}$/;
const CATEGORIES = ["numeric", "equality", "nullish", "logical", "coercion"];

function validateValue(value, where, errors) {
  if (!value || typeof value !== "object") errors.push(`${where}: missing value`);
  else if (value.type === "number") {
    if (!HEX64.test(value.bits ?? "")) errors.push(`${where}: number needs exact lowercase binary64 bits`);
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
    for (const [i, arg] of (row.args ?? []).entries()) validateValue(arg, `${row.id} argument ${i}`, errors);
    validateValue(row.expected, `${row.id} expected`, errors);
    if (row.status === "supported") supported++;
    else if (row.status === "unsupported") {
      unsupported++;
      if (!row.unsupported) errors.push(`${row.id}: unsupported row needs a reason`);
    } else errors.push(`${row.id}: unknown status ${row.status}`);
  }
  if (supported < 25) errors.push(`too few supported rows for a meaningful probe: ${supported}`);
  if (unsupported < 5) errors.push(`too few explicitly unsupported rows: ${unsupported}`);
  for (const category of CATEGORIES) if (!categories.has(category)) errors.push(`missing category ${category}`);
  for (const name of Object.keys(OPERATIONS)) if (!(rows ?? []).some(row => row.function === name && row.status === "supported")) errors.push(`operation ${name} has no supported row`);
  if (!manifest.extraction?.includes("Node is not executed as the oracle")) errors.push("extraction note must say Node is not the oracle");
  if (errors.length) throw new Error(`invalid Test262 manifest:\n- ${errors.join("\n- ")}`);
  return { supported, unsupported, total: rows.length };
}

export function leanValue(value) {
  switch (value.type) {
    case "number": return `(.num (F64.ofBits ${value.bits}))`;
    case "bigint": return `(.big (${value.value}))`;
    case "boolean": return `(.bool ${value.value})`;
    case "string": return `(.str [${Array.from({ length: value.value.length }, (_, i) => value.value.charCodeAt(i)).join(", ")}])`;
    case "null": return ".null";
    case "undefined": return ".undef";
    default: throw new Error(`no Lean encoding for ${value.type}`);
  }
}

const q = JSON.stringify;

export function evaluatorLean(manifest) {
  const lines = [
    "",
    "def report262 (label : String) (out : Out Val) (expected : Val) : IO Unit := ",
    "  IO.println (match out with",
    `    | .ok v _ => if v = expected then s!"${MARKER}pass {label}" else s!"${MARKER}differ {label}"`,
    `    | .thrown _ _ => s!"${MARKER}thrown {label}"`,
    `    | .stuck => s!"${MARKER}stuck {label}")`,
    "",
    "def reportUnsupported262 (label : String) (out : Out Val) (expected : Val) : IO Unit := ",
    "  IO.println (match out with",
    `    | .ok v _ => if v = expected then s!"${MARKER}unexpected-supported {label}" else s!"${MARKER}wrong-value {label}"`,
    `    | .thrown _ _ => s!"${MARKER}unmodeled {label}"`,
    `    | .stuck => s!"${MARKER}unmodeled {label}")`,
    "",
  ];
  for (const row of manifest.rows) {
    const report = row.status === "supported" ? "report262" : "reportUnsupported262";
    const args = row.args.map(leanValue).join(", ");
    lines.push(`#eval ${report} ${q(row.id)} (Core.run 128 Gen.prog Gen.src_ops_${row.function} [${args}] []) ${leanValue(row.expected)}`);
  }
  // Negative control, isolated from every conformance row: this deliberately wrong
  // model of addition subtracts. It must report `differ`, proving the comparison is live.
  lines.push(
    "",
    "def wrongAddControl : Fn := { params := [\"a\", \"b\"], body := [",
    "    .ret (.bin .sub (.var \"a\") (.var \"b\"))] }",
    `#eval report262 "negative-control" (Core.run 128 Gen.prog wrongAddControl [(.num (F64.ofInt 1)), (.num (F64.ofInt 1))] []) (.num (F64.ofInt 2))`,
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
  writeFileSync(join(outDir, "rows.json"), JSON.stringify({ counts, rows: manifest.rows.map(({ id, status, category }) => ({ id, status, category })) }, null, 2));
  return { lean, counts, leanFile: join(outDir, "Conformance.lean"), rowsFile: join(outDir, "rows.json") };
}
