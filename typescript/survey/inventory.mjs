// Inventory the deliberately scoped callable surface a scorecard workload targets:
// exported non-type function declarations and variables initialized directly by a
// function or arrow in production `.ts` files. This is a syntactic source
// inventory, not a claim about a package's whole public API. Re-export-only
// callables, wrapper-created callables, methods, `.mts`/`.cts`/`.tsx` files and
// type-only exports are outside the metric. Symlinks are never followed: a link
// can escape the package or close a directory loop, so linked files and
// directories are excluded conservatively.
//
// Sampling and denominator freezes must happen before the translator classifies
// any function.
//
// Usage: node survey/inventory.mjs <config.json>
// config: { root, exclude?: string[] }
// Prints { targets, files } as stable, package-relative POSIX paths.

import { createHash } from "node:crypto";
import { lstatSync, readdirSync, readFileSync } from "node:fs";
import { join, relative, sep } from "node:path";
import ts from "typescript";

const SKIP_DIR = /(^|\/)(node_modules|dist|build|out|coverage|\.next|\.git|vendor|generated|__generated__|__tests__|__mocks__|__fixtures__|fixtures|mocks?|tests?|e2e|cypress|playwright|stories|storybook|examples?|docs?|benchmarks?|scripts)(\/|$)/i;
const SKIP_FILE = /(\.d\.ts|\.(test|test-d|test-prop|spec|e2e|stories|bench|mock|generated|gen|min)\.ts|\.config\.ts)$/i;

export function sourceFiles(root, exclude = []) {
  const extra = exclude.map(pattern => new RegExp(pattern));
  const found = [];
  const walk = directory => {
    for (const name of readdirSync(directory).sort()) {
      const path = join(directory, name);
      const rel = relative(root, path).split(sep).join("/");
      let stat;
      try { stat = lstatSync(path); } catch { continue; }
      if (stat.isSymbolicLink()) continue;
      if (stat.isDirectory()) {
        if (!SKIP_DIR.test(`${rel}/`) && !extra.some(pattern => pattern.test(`${rel}/`))) walk(path);
        continue;
      }
      if (!name.endsWith(".ts") || SKIP_FILE.test(name) || SKIP_DIR.test(rel) || extra.some(pattern => pattern.test(rel))) continue;
      found.push(rel);
    }
  };
  walk(root);
  return found.sort();
}

export function exportedTargets(root, files) {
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
  const targets = new Set();
  for (const path of files) {
    const absolute = join(root, path);
    const file = ts.createSourceFile(absolute, readFileSync(absolute, "utf8"), ts.ScriptTarget.Latest, true);
    const declared = new Map();
    const exportedNames = new Set();
    for (const statement of file.statements) {
      for (const name of functionNames(statement)) {
        declared.set(name, statement);
        if (exported(statement)) exportedNames.add(name);
      }
      if (ts.isExportDeclaration(statement) && !statement.moduleSpecifier && !statement.isTypeOnly
          && ts.isNamedExports(statement.exportClause)) {
        for (const element of statement.exportClause.elements) {
          if (!element.isTypeOnly) exportedNames.add((element.propertyName ?? element.name).text);
        }
      }
      if (ts.isExportAssignment(statement) && !statement.isExportEquals && ts.isIdentifier(statement.expression)) {
        exportedNames.add(statement.expression.text);
      }
    }
    for (const name of exportedNames) if (declared.has(name)) targets.add(`${path}::${name}`);
  }
  return [...targets].sort();
}

export function inventory(root, exclude = []) {
  const files = sourceFiles(root, exclude);
  const targets = exportedTargets(root, files);
  const digest = createHash("sha256").update(`${files.join("\n")}\0${targets.join("\n")}\n`).digest("hex");
  return { files, targets, denominator: targets.length, sha256: digest };
}

if (process.argv[1]?.endsWith("inventory.mjs")) {
  const config = JSON.parse(readFileSync(process.argv[2], "utf8"));
  console.log(JSON.stringify(inventory(config.root, config.exclude ?? [])));
}
