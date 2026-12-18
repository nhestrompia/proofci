// Say which exported functions of a package the translator accepts, and why it
// refuses the others. For coding agents: run this before writing a guarantee to
// know what can be named in proofci.yaml. Reads and type-checks the code, never
// runs it.
//
// Usage: node probe.mjs <config.json>
//   config: { root, module, repository, assumes, effects, progress }
// Prints a JSON result on stdout. `progress`, when set, is a file that receives
// the same JSON document after every batch, so a fatal exit still leaves a
// partial scan (files not reached are marked `skipped`).

import { readFileSync, realpathSync, writeFileSync } from "node:fs";
import { relative, sep } from "node:path";
import ts from "typescript";
import { Unsupported, translate } from "./translate.mjs";
import { workspacePaths } from "./paths.mjs";
import { refusalCode } from "./hints.mjs";

// Exported function declarations and exported `const f = (...) => ...`: what a
// manifest target can name. Class methods and re-exports can't, so they are
// left out rather than reported as refused. `export default f` names the same
// declaration as `export const f`.
//
// Files are only parsed, never type-checked: a program over a whole real-world
// package exhausts Node's heap before a single function is scanned. The type
// check happens per batch inside `translate`, over the target files alone.
function targets(root, files) {
  const exported = node => Boolean(ts.getCombinedModifierFlags(node) & ts.ModifierFlags.Export);
  const functionNames = statement => {
    if (ts.isFunctionDeclaration(statement) && statement.body && statement.name) return [statement.name.text];
    if (ts.isVariableStatement(statement)) {
      return statement.declarationList.declarations
        .filter(d => ts.isIdentifier(d.name) && d.initializer
          && (ts.isArrowFunction(d.initializer) || ts.isFunctionExpression(d.initializer)))
        .map(d => d.name.text);
    }
    return [];
  };
  const found = [];
  const realRoot = realpathSync(root);
  for (const name of files) {
    // macOS exposes /var/folders through /private/var/folders: compare real
    // paths on both sides or every target is mistaken for one outside root.
    const path = relative(realRoot, realpathSync(name)).split(sep).join("/");
    if (path.startsWith("..")) continue;
    const file = ts.createSourceFile(name, readFileSync(name, "utf8"), ts.ScriptTarget.Latest, true);
    if (file.isDeclarationFile) continue;
    const declared = new Map();
    const exportedNames = new Set();
    for (const statement of file.statements) {
      for (const name of functionNames(statement)) {
        declared.set(name, statement);
        if (exported(statement)) exportedNames.add(name);
      }
      // `export { f }` exports a declaration that carries no modifier of its own.
      // `export type { f }` and `export { type f }` export only its type.
      if (ts.isExportDeclaration(statement) && !statement.moduleSpecifier && !statement.isTypeOnly
          && ts.isNamedExports(statement.exportClause)) {
        for (const element of statement.exportClause.elements) {
          if (!element.isTypeOnly) exportedNames.add((element.propertyName ?? element.name).text);
        }
      }
      // `export default f` where f is a top-level function declaration or
      // `const f = (...) => ...` of the same file.
      if (ts.isExportAssignment(statement) && !statement.isExportEquals
          && ts.isIdentifier(statement.expression)) {
        exportedNames.add(statement.expression.text);
      }
    }
    for (const name of exportedNames) {
      if (declared.has(name)) found.push(`${path}::${name}`);
    }
  }
  return found.sort();
}

const options = (root, module, repository, assumes, effects) => ({
  root, module: module ?? "Probe", repository: repository ?? root,
  paths: workspacePaths(repository ?? root), requireTypes: true,
  assumes: assumes ?? [], effects: effects ?? [],
  // stubs: false — a probe lists refusals rather than keeping the contract
  // elaborating, so a refusal is never upgraded to a fatal.
  stubs: false });

const crashReason = error =>
  `translator crash: ${String(error?.message ?? error).split("\n")[0]}\n`
  + "How to fix: this is a translator bug, not your code — please report it; "
  + "the rest of the package still scans";

// Files per translation run: each run type-checks its target files (and the
// declarations they import) fresh, so memory stays bounded on packages with
// thousands of files.
const BATCH_FILES = 40;

export function probe({ root, module, repository, assumes, effects, progress, translate: run = translate }) {
  const files = ts.sys.readDirectory(root, [".ts", ".tsx", ".mts", ".cts"], undefined, undefined);
  const list = targets(root, files);
  const byFile = new Map();
  for (const target of list) {
    const file = target.split("::")[0];
    byFile.set(file, [...(byFile.get(file) ?? []), target]);
  }
  const groups = [...byFile.entries()];
  const failures = {};
  const signatures = {};
  const effectsUsed = {};
  const recordTypes = new Map();
  const effectOps = new Map();
  let fatal = null;
  const done = new Set();

  // A scan is the discovery surface for contract authoring too: keep the same
  // signature/record/effect metadata `translate` computes, keyed exactly like
  // its result. These are types and Lean names only, never executed code.
  const absorb = result => {
    Object.assign(failures, result.failures);
    Object.assign(signatures, result.signatures ?? {});
    Object.assign(effectsUsed, result.effects ?? {});
    for (const record of result.records ?? []) recordTypes.set(JSON.stringify(record), record);
    for (const op of result.effectList ?? []) effectOps.set(op.id, op);
  };

  const document = () => {
    const functions = list.map(function_ => {
      const file = function_.split("::")[0];
      if (!done.has(file)) return { function: function_, translated: false, skipped: true };
      return {
        function: function_,
        translated: !(function_ in failures),
        ...(failures[function_]
          ? { reason: failures[function_], code: refusalCode(failures[function_]) } : {}),
      };
    });
    const byCode = {};
    for (const f of functions) if (!f.translated && !f.skipped) byCode[f.code] = (byCode[f.code] ?? 0) + 1;
    const translated = functions.filter(f => f.translated).length;
    const skipped = functions.filter(f => f.skipped).length;
    return { module: module ?? "Probe", functions, signatures,
      records: [...recordTypes.values()], effects: effectsUsed, effectList: [...effectOps.values()],
      summary: { total: functions.length, translated, refused: functions.length - translated - skipped, by_code: byCode,
        ...(skipped ? { skipped } : {}) },
      ...(skipped ? { files_skipped: groups.map(([file]) => file).filter(f => !done.has(f)) } : {}),
      ...(fatal ? { fatal } : {}) };
  };
  const checkpoint = () => { if (progress) writeFileSync(progress, JSON.stringify(document())); };

  for (let at = 0; at < groups.length; at += BATCH_FILES) {
    const batch = groups.slice(at, at + BATCH_FILES);
    const batchTargets = batch.flatMap(([, targets]) => targets);
    try {
      const result = run({ ...options(root, module, repository, assumes, effects), targets: batchTargets });
      absorb(result);
      // A fatal the batch produced belongs to its files only.
      if (result.fatal) for (const target of batchTargets) failures[target] ??= result.fatal;
    } catch (error) {
      if (error instanceof Unsupported) {
        // A refusal raised outside any one function's translation is about the
        // package itself (a file it can't read, a program-wide problem).
        for (const target of batchTargets) failures[target] = error.message;
      } else {
        // A crash (e.g. a TypeScript debug failure on one file's syntax) is not
        // a refusal: retry file by file so the broken file is reported as
        // refused with the `translator-crash` code and the rest still scans.
        for (const [, group] of batch) {
          try {
            const single = run({ ...options(root, module, repository, assumes, effects), targets: group });
            absorb(single);
            if (single.fatal) for (const target of group) failures[target] ??= single.fatal;
          } catch (again) {
            if (again instanceof Unsupported) {
              for (const target of group) failures[target] = again.message;
            } else {
              for (const target of group) failures[target] = crashReason(again);
            }
          }
        }
      }
    }
    for (const [file] of batch) done.add(file);
    checkpoint();
  }
  return document();
}

if (process.argv[1]?.endsWith("probe.mjs")) {
  const config = JSON.parse(readFileSync(process.argv[2], "utf8"));
  console.log(JSON.stringify(probe(config)));
}
