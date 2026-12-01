// Committed mutants: an agent-written buggy version of one function, shipped as
// a full replacement of its module. `checkMutant` validates that only the named
// function differs from the module it was written against (same signature,
// different body) and splices that function into the module under test.
import { readFileSync, writeFileSync } from "node:fs";
import ts from "typescript";

function parse(name, text) {
  return ts.createSourceFile(name, text, ts.ScriptTarget.Latest, true,
    /\.[cm]?tsx$/.test(name) ? ts.ScriptKind.TSX : ts.ScriptKind.TS);
}

// The token texts of a node: comments and layout don't count as a change.
function tokens(source, node) {
  const scanner = ts.createScanner(ts.ScriptTarget.Latest, true, source.languageVariant,
    source.text.slice(node.getStart(source), node.end));
  const out = [];
  for (let kind = scanner.scan(); kind !== ts.SyntaxKind.EndOfFileToken; kind = scanner.scan())
    out.push({ text: scanner.getTokenText(), pos: node.getStart(source) + scanner.getTokenPos() });
  return out;
}

const same = (a, b) => a.length === b.length && a.every((t, i) => t.text === b[i].text);

// The top-level declaration of function `name`: `function name` or
// `const name = (…) => …` / `function (…) {…}`.
function find(source, name) {
  for (const statement of source.statements) {
    if (ts.isFunctionDeclaration(statement) && statement.name?.text === name)
      return { statement, fn: statement };
    if (ts.isVariableStatement(statement)) {
      const decls = statement.declarationList.declarations;
      const decl = decls.find(d => ts.isIdentifier(d.name) && d.name.text === name);
      if (!decl) continue;
      if (decls.length !== 1) return { statement, fn: null, why: `\`${name}\` shares its declaration with other names` };
      const init = decl.initializer;
      const fn = init && (ts.isArrowFunction(init) || ts.isFunctionExpression(init)) ? init : null;
      return { statement, fn, decl, why: fn ? undefined : `\`${name}\` is not a function` };
    }
  }
  return null;
}

// Everything but the body: modifiers, type parameters, parameters, return type
// (and a `const` declaration's own type annotation).
function signature(source, found) {
  const { statement, fn, decl } = found;
  const parts = [];
  if (statement.modifiers) for (const m of statement.modifiers) parts.push(...tokens(source, m));
  if (decl?.type) parts.push(...tokens(source, decl.type));
  if (fn.modifiers) for (const m of fn.modifiers) parts.push(...tokens(source, m));
  if (fn.asteriskToken) parts.push({ text: "*" });
  for (const t of fn.typeParameters ?? []) parts.push(...tokens(source, t), { text: "," });
  for (const p of fn.parameters) parts.push(...tokens(source, p), { text: "," });
  if (fn.type) parts.push(...tokens(source, fn.type));
  return parts;
}

function lineOf(source, pos) {
  return source.getLineAndCharacterOfPosition(pos).line;
}

/** `{reference, mutant, target, name, file}` (texts) -> `{ok, reason?, source?, line?, text?}`.
 * `line` is the 1-based line in the spliced module where the mutant first
 * differs; `text` is that line of the mutant. */
export function checkMutant({ reference, mutant, target, name, file = "module.ts", strict = true }) {
  const ref = parse(file, reference), mut = parse(file, mutant), tgt = parse(file, target);
  for (const [source, label] of [[mut, "the mutant"], [ref, "the code it was written against"]]) {
    const problems = source.parseDiagnostics ?? [];
    if (problems.length) {
      const d = problems[0];
      return { ok: false, reason: `${label} does not parse (line ${lineOf(source, d.start) + 1}: ${ts.flattenDiagnosticMessageText(d.messageText, " ")})` };
    }
  }
  const r = find(ref, name), m = find(mut, name), t = find(tgt, name);
  if (!r?.fn) return { ok: false, reason: r?.why ?? `the code it was written against has no top-level function \`${name}\`` };
  if (!m?.fn) return { ok: false, reason: m?.why ?? `the mutant has no top-level function \`${name}\`` };
  if (!t?.fn) return { ok: false, reason: t?.why ?? `the module no longer has a top-level function \`${name}\`` };
  // `strict: false` is for a mutant the protected base already has: it was
  // checked when it was added, and later edits to the rest of the module must
  // not invalidate it. Only its function is spliced; its signature must match
  // the code's and its body must still differ.
  if (strict) {
    const others = (source, found) => source.statements.filter(s => s !== found.statement).map(s => tokens(source, s));
    const ro = others(ref, r), mo = others(mut, m);
    if (ro.length !== mo.length || ro.some((toks, i) => !same(toks, mo[i])))
      return { ok: false, reason: `the mutant changes code outside \`${name}\`; only that function may differ` };
    if (!same(signature(ref, r), signature(mut, m)))
      return { ok: false, reason: `the mutant changes the signature of \`${name}\`; only its body may differ` };
  }
  else if (!same(signature(tgt, t), signature(mut, m)))
    return { ok: false, reason: `the mutant's signature of \`${name}\` no longer matches the code; only its body may differ` };
  const rb = tokens(strict ? ref : tgt, strict ? r.statement : t.statement), mb = tokens(mut, m.statement);
  if (same(rb, mb)) return { ok: false, reason: `the mutant does not change \`${name}\`` };
  let k = 0;
  while (k < rb.length && k < mb.length && rb[k].text === mb[k].text) k++;
  const at = (mb[k] ?? mb[mb.length - 1]).pos;
  const mStart = m.statement.getStart(mut), tStart = t.statement.getStart(tgt);
  const offset = lineOf(mut, at) - lineOf(mut, mStart);
  const declText = mutant.slice(mStart, m.statement.end);
  const source = target.slice(0, tStart) + declText + target.slice(t.statement.end);
  const text = mutant.split("\n")[lineOf(mut, at)].trim();
  return { ok: true, source, line: lineOf(tgt, tStart) + offset + 1, text };
}

if (process.argv[1]?.endsWith("mutant.mjs")) {
  const config = JSON.parse(readFileSync(process.argv[2], "utf8"));
  const read = p => readFileSync(p, "utf8");
  const result = checkMutant({ reference: read(config.reference), mutant: read(config.mutant),
                               target: read(config.target), name: config.name, file: config.file,
                               strict: config.strict !== false });
  if (result.ok) {
    writeFileSync(config.out, result.source);
    delete result.source;
  }
  console.log(JSON.stringify(result));
}
