// Runs translated functions in Node on generated inputs and writes a Lean file
// that replays them against the model. The two must agree wherever the model
// returns a value. A disagreement means the translator or the runtime is wrong.
//
// Usage: node differential.mjs <config.json>
//   config: { root, out, module, signatures, files, imports, cases }

import { closeSync, existsSync, mkdirSync, openSync, readFileSync, readdirSync, realpathSync, writeFileSync, writeSync } from "node:fs";
import { dirname, join, posix, relative } from "node:path";
import { pathToFileURL } from "node:url";
import ts from "typescript";
import { protectedPaths } from "./paths.mjs";

const MAX = Number.MAX_SAFE_INTEGER;
const DBL_EDGES = [NaN, Infinity, -Infinity, -0, 0.1, 0.2, 0.5, -0.5, 2 ** 53, 2 ** 53 - 1, -(2 ** 53), 5e-324,
  1.7976931348623157e308, Number.EPSILON, 0.49999999999999994, -0.49999999999999994, 1 / 3];
const EDGES = [0, 1, -1, 2, -2, 3, 7, 10, -10, 100, 500, 1000, 9999, 10000, 10001, 94906265, 94906266, 2 ** 31, 2 ** 32, 2 ** 52, MAX - 1, MAX, -MAX];

const TEXTS = ["", "a", "b", "abc", " x ", "A-b", "a,b,c", ",", ",,", "Hello World", "é", "😀", "a😀b", "\ud800", "ÄB", "\t\n", "12", "$&", " 42 ", "-7", "+3", "007", "-0", "1e3", "0x1F", "1.5", "9007199254740993"];

// Code units for generated strings: ASCII, and halves of a surrogate pair that may or may not meet.
const UNITS = ["a", "b", "x", "A", "Z", "0", "7", " ", "\t", "\n", "-", "_", ",", ";", ".", "é", "\ud83d", "\ude00", "😀"];

// Every object of a class or library type the test makes gets its own number, which is also how the Lean
// side names it (`Js.Handle.mk n`). The same number is the same object.
let handles = 0;

// Whether a value of `type` can hold the type it sits in (`{ kind: "recursive" }` names that type).
// Whether a value of `type` can hold a recursive one, through any field (types that hold each
// other recur through a record or union described in full); and whether it must.
const recurs = type => type.kind === "recursive" || ["array", "set", "optional"].includes(type.kind) && recurs(type.item ?? type.inner)
  || type.kind === "map" && recurs(type.value)
  || type.kind === "record" && type.fields.some(f => recurs(f.type))
  || type.kind === "tagged" && type.variants.some(v => v.fields.some(f => recurs(f.type)));
const mustRecur = type => type.kind === "recursive"
  || type.kind === "record" && type.fields.some(f => mustRecur(f.type))
  || type.kind === "tagged" && type.variants.every(v => v.fields.some(f => mustRecur(f.type)));
// How deep a recursive value is generated: below this, a recursive field is empty where it can be.
const DEPTH = 3;

export function generator(seed, literals = {}) {
  let state = seed >>> 0;
  const next = () => {
    state = (state + 0x6d2b79f5) >>> 0;
    let t = state;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
  const pick = list => list[Math.floor(next() * list.length)];
  // Literals the contract's hypotheses name: biased into the pools so a hypothesis
  // like `offset = 20` or `query.tag = "a"` is actually exercised sometimes.
  const numberLiterals = (literals.numbers ?? []).filter(Number.isSafeInteger);
  const stringLiterals = (literals.strings ?? []).filter(s => typeof s === "string");
  const number = () => {
    const shape = next();
    if (shape < 0.45) return Math.floor(next() * 2001) - 1000;
    if (shape < 0.75) return pick(EDGES);
    if (shape < 0.9) return Math.floor(next() * 200_000_001) - 100_000_000;
    return Math.floor((next() - 0.5) * 2 * MAX);
  };
  const dbl = () => {
    const shape = next();
    if (shape < 0.3) return number();
    if (shape < 0.5) return pick(DBL_EDGES);
    if (shape < 0.7) return (next() - 0.5) * 200;
    return next() < 0.5 ? number() / 7 : (next() - 0.5) * 1e308;
  };
  const defs = new Map();
  let depth = 0;
  const deep = type => depth >= DEPTH && recurs(type);
  const value = type => {
    switch (type.kind) {
      case "number": return numberLiterals.length && next() < 0.35 ? pick(numberLiterals) : number();
      case "double": return numberLiterals.length && next() < 0.15 ? pick(numberLiterals) : dbl();
      case "boolean": return next() < 0.5;
      case "bigint": return BigInt(number()) * (next() < 0.2 ? 1000000007n : 1n);
      case "void": return undefined;
      case "generic": return number();
      case "string": return stringLiterals.length && next() < 0.35 ? pick(stringLiterals)
        : next() < 0.5 ? pick(TEXTS) : Array.from({ length: Math.floor(next() * 9) }, () => pick(UNITS)).join("");
      case "map": return new Map(Array.from({ length: Math.floor(next() * 5) }, () => [value(type.key), value(type.value)]));
      case "dict": return Object.fromEntries(Array.from({ length: Math.floor(next() * 5) }, () => [pick(KEYS), value(type.value)]));
      case "set": return new Set(Array.from({ length: Math.floor(next() * 5) }, () => value(type.item)));
      case "array": return Array.from({ length: deep(type.item) || next() < 0.15 ? 0 : Math.floor(next() * (depth ? 4 : 7)) }, () => value(type.item));
      case "optional": return next() < 0.45 || deep(type.inner) ? (type.nothing === "null" ? null : undefined) : value(type.inner);
      case "recursive": {
        depth += 1;
        try { return value(defs.get(type.lean)); } finally { depth -= 1; }
      }
      case "enum": return pick(type.tags).tag;
      case "handle": return { __proofciHandle: handles += 1, __class: type.name };
      case "record": defs.set(type.lean, type); return Object.fromEntries(type.fields.map(f => [f.name, value(f.type)]));
      case "tagged": {
        defs.set(type.lean, type);
        // The translator refuses a recursive type with no variant that ends.
        const ends = type.variants.filter(v => v.fields.every(f => !mustRecur(f.type)));
        const variant = pick(depth >= DEPTH && ends.length ? ends : type.variants);
        return { kind: variant.tag, ...Object.fromEntries(variant.fields.map(f => [f.name, value(f.type)])) };
      }
      default: throw new Error(`no generator for ${type.kind}`);
    }
  };
  return value;
}

const KEYS = ["a", "b", "id", "name", "x1", "Key", "a b", "0", "12", "toString", "__proto__", "é"];
const PROTO = new Set(["__proto__", "__class", "constructor", "hasOwnProperty", "isPrototypeOf", "propertyIsEnumerable",
  "toLocaleString", "toString", "valueOf", "__defineGetter__", "__defineSetter__", "__lookupGetter__", "__lookupSetter__"]);
// The keys `Js.keyOk` allows in a record of dynamic keys.
export const keyOk = k => k !== "" && /^[\x00-\x7f]*$/.test(k) && !/^[0-9]+$/.test(k) && !PROTO.has(k);

// The Lean spelling of a JavaScript value, or undefined if it isn't of `type`.
const onPath = new Set();
export function term(type, value, defs = new Map()) {
  const at = (inner, v) => term(inner, v, defs);
  switch (type.kind) {
    case "number":
      if (!Number.isSafeInteger(value)) return undefined;
      return `(Js.lit (${value === 0 ? 0 : value}))`;
    case "double": {
      if (typeof value !== "number") return undefined;
      const buf = new DataView(new ArrayBuffer(8));
      buf.setFloat64(0, value);
      return `(Js.Dbl.lit 0x${buf.getBigUint64(0).toString(16)})`;
    }
    case "boolean":
      return typeof value === "boolean" ? String(value) : undefined;
    case "bigint":
      return typeof value === "bigint" ? `(${value} : Int)` : undefined;
    case "void":
      return value === undefined ? "()" : undefined;
    case "string": {
      if (typeof value !== "string") return undefined;
      const units = Array.from({ length: value.length }, (_, i) => value.charCodeAt(i));
      return `([${units.join(", ")}] : Js.Str)`;
    }
    case "map": {
      if (!(value instanceof Map)) return undefined;
      const parts = [...value].map(([k, v]) => [at(type.key, k), at(type.value, v)]);
      return parts.flat().includes(undefined) ? undefined : `[${parts.map(([k, v]) => `(${k}, ${v})`).join(", ")}]`;
    }
    case "dict": {
      if (typeof value !== "object" || value === null || Object.getPrototypeOf(value) !== Object.prototype) return undefined;
      const entries = Object.entries(value);
      if (Object.keys(value).length !== Reflect.ownKeys(value).length || entries.some(([k]) => !keyOk(k))) return undefined;
      const parts = entries.map(([k, v]) => [term({ kind: "string" }, k), term(type.value, v)]);
      return parts.flat().includes(undefined) ? undefined : `([${parts.map(([k, v]) => `(${k}, ${v})`).join(", ")}] : Js.Dict Js.Str _)`;
    }
    case "set": {
      if (!(value instanceof Set)) return undefined;
      const parts = [...value].map(item => at(type.item, item));
      return parts.includes(undefined) ? undefined : `[${parts.join(", ")}]`;
    }
    case "array": {
      if (!Array.isArray(value)) return undefined;
      const parts = value.map(item => at(type.item, item));
      return parts.includes(undefined) ? undefined : `[${parts.join(", ")}]`;
    }
    case "optional": {
      if (value === (type.nothing === "null" ? null : undefined) || (type.both && value == null)) return "none";
      const inner = at(type.inner, value);
      return inner === undefined ? undefined : `(some ${inner})`;
    }
    case "generic":
      return term({ kind: "number" }, value);
    case "handle":
      return Number.isSafeInteger(value?.__proofciHandle) ? `(Js.Handle.mk ${value.__proofciHandle})` : undefined;
    case "enum": {
      const tag = type.tags.find(t => t.tag === value);
      return tag ? `_root_.${type.lean}.${tag.lean}` : undefined;
    }
    // A cycle has no Lean value.
    case "recursive": {
      if (onPath.has(value)) return undefined;
      onPath.add(value);
      try { return at(defs.get(type.lean), value); } finally { onPath.delete(value); }
    }
    case "record": {
      defs.set(type.lean, type);
      if (typeof value !== "object" || value === null) return undefined;
      const parts = type.fields.map(f => at(f.type, value[f.name]));
      if (parts.includes(undefined)) return undefined;
      return `(_root_.${type.lean}.mk ${parts.join(" ")})`;
    }
    case "tagged": {
      defs.set(type.lean, type);
      if (typeof value !== "object" || value === null) return undefined;
      const variant = type.variants.find(v => v.tag === value.kind);
      if (!variant) return undefined;
      const parts = variant.fields.map(f => at(f.type, value[f.name]));
      if (parts.includes(undefined)) return undefined;
      return `(_root_.${type.lean}.${variant.lean} ${parts.join(" ")})`;
    }
    default: return undefined;
  }
}

const show = value => JSON.stringify(value, (_, v) => {
  if (typeof v === "bigint") return `${v}n`;
  if (v instanceof Map || v instanceof Set) return [...v];
  return v;
});

// Stands in for code the targets don't reach. Those modules may only be loaded by
// something else in the file, so a stand-in has to survive any use at load time.
const STAND_IN = `const stub = new Proxy(function () {}, {
  get: (_, key) => (key === Symbol.toPrimitive ? () => 0 : stub),
  apply: () => stub,
  construct: () => stub,
});
export default stub;
`;

// A file's emitted module path: `../other-pkg/x.ts` (a file a workspace package resolved
// outside the package root) is normalized to a path inside `out`, or imports and stand-ins
// would be written and referenced outside it.
const module_ = file => file.replace(/\.tsx?$/, ".mjs").split("/")
  .filter(part => part !== "." && part !== "")
  // `..` becomes `__up` and a literal `__up*` doubles its prefix, so two different
  // source paths can never collide and nothing escapes the output directory.
  .map(part => part === ".." ? "__up" : part.startsWith("__up") ? `__up${part}` : part)
  .join("/");

// The names a top-level statement binds, so a run can keep only the ones its targets need.
function boundNames(statement) {
  const names = new Set();
  const bind = pattern => {
    if (ts.isIdentifier(pattern)) names.add(pattern.text);
    else if (ts.isBindingElement(pattern)) bind(pattern.name);
    else if (ts.isObjectBindingPattern(pattern) || ts.isArrayBindingPattern(pattern)) pattern.elements.forEach(bind);
  };
  if ((ts.isFunctionDeclaration(statement) || ts.isClassDeclaration(statement)) && statement.name) names.add(statement.name.text);
  if (ts.isVariableStatement(statement)) statement.declarationList.declarations.forEach(d => bind(d.name));
  if (ts.isImportDeclaration(statement) && statement.importClause) {
    const clause = statement.importClause;
    if (clause.name) names.add(clause.name.text);
    if (clause.namedBindings && ts.isNamespaceImport(clause.namedBindings)) names.add(clause.namedBindings.name.text);
    else clause.namedBindings?.elements.forEach(e => names.add(e.name.text));
  }
  if (ts.isExportAssignment(statement)) names.add("default");
  // `export {x}`/`export {x as pub}` bind the public names; `export *` binds nothing known.
  if (ts.isExportDeclaration(statement) && statement.exportClause)
    for (const el of statement.exportClause.elements) names.add(el.name.text);
  return names;
}

// Whether an identifier occurrence names a value the module level provides, rather than a
// property key, a label, a declaration's own name or a binding position.
function isReference(node) {
  const parent = node.parent;
  if (!parent) return true;
  if (ts.isPropertyAccessExpression(parent) && parent.name === node) return false;
  if ((ts.isPropertyAssignment(parent) || ts.isEnumMember(parent)) && parent.name === node) return false;
  if (ts.isBindingElement(parent) || ts.isImportSpecifier(parent) || ts.isExportSpecifier(parent)) return false;
  if (ts.isParameter(parent)) return parent.name !== node; // a default like `n = LIMIT` still reads it
  if ((ts.isFunctionDeclaration(parent) || ts.isClassDeclaration(parent) || ts.isVariableDeclaration(parent)
    || ts.isFunctionExpression(parent) || ts.isClassExpression(parent)) && parent.name === node) return false;
  if ((ts.isMethodDeclaration(parent) || ts.isGetAccessorDeclaration(parent) || ts.isSetAccessorDeclaration(parent)
    || ts.isPropertyDeclaration(parent) || ts.isMethodSignature?.(parent)) && parent.name === node) return false;
  if (ts.isLabeledStatement(parent) || ts.isBreakOrContinueStatement(parent)) return false;
  if (ts.isImportClause(parent) || ts.isNamespaceImport(parent) || ts.isImportCall?.(parent)) return false;
  return true;
}

// The names bound inside `root` that hide a module-level one. Over-approximating is safe (it
// only keeps a little more), missing one is not — every binding form a transpiled module holds
// must be covered.
function localBindings(root) {
  const bound = new Set();
  const bind = pattern => {
    if (!pattern) return;
    if (ts.isIdentifier(pattern)) bound.add(pattern.text);
    else if (ts.isBindingElement(pattern)) bind(pattern.name);
    else if (ts.isObjectBindingPattern(pattern) || ts.isArrayBindingPattern(pattern)) pattern.elements.forEach(el => bind(el.name ?? el));
  };
  const walk = node => {
    if ((ts.isFunctionDeclaration(node) || ts.isFunctionExpression(node)) && node.name) bound.add(node.name.text);
    if ((ts.isClassDeclaration(node) || ts.isClassExpression(node)) && node.name) bound.add(node.name.text);
    if (ts.isVariableDeclaration(node)) bind(node.name);
    if (ts.isParameter(node)) bind(node.name);
    if (ts.isCatchClause(node) && node.variableDeclaration) bind(node.variableDeclaration.name);
    if (ts.isBindingElement(node)) bind(node.name);
    ts.forEachChild(node, walk);
  };
  walk(root);
  return bound;
}

// The module-level names a statement needs, and the module-level names it writes.
const SCOPED = node => ts.isBlock(node) || ts.isFunctionLike(node) || ts.isCatchClause(node)
  || ts.isForStatement(node) || ts.isForInOrOfStatement(node);

// Function and method bodies (and instance class field initializers) run lazily —
// they only count when the whole statement's init-time effect is asked for. Static
// field initializers, static blocks and computed member names DO run at class
// definition, so they stay eager.
const isStatic = node => ts.getModifiers?.(node)?.some(m => m.kind === ts.SyntaxKind.StaticKeyword);
const lazy = node => ts.isFunctionLike(node) || ts.isMethodDeclaration(node)
  || ts.isGetAccessorDeclaration(node) || ts.isSetAccessorDeclaration(node)
  || (ts.isPropertyDeclaration(node) && !isStatic(node));

// A `throw` that executes at module load aborts the whole module — no target can
// run in real JavaScript. Throws inside lazy bodies don't run, and a `try`'s
// `catch` swallows its block's, so only the catch/finally arms count there.
function eagerThrow(statement) {
  let found = false;
  const walk = node => {
    if (found || lazy(node)) return;
    if (ts.isThrowStatement(node)) { found = true; return; }
    if (ts.isTryStatement(node)) {
      if (node.catchClause) walk(node.catchClause);
      if (node.finallyBlock) walk(node.finallyBlock);
      return;
    }
    ts.forEachChild(node, walk);
  };
  walk(statement);
  return found;
}

function dependencies(statement, eagerOnly = false) {
  const needs = new Set(), writes = new Set(), calls = new Set();
  const lhs = node => {
    for (;;) {
      if (ts.isParenthesizedExpression(node)) { node = node.expression; continue; }
      return node;
    }
  };

  // A module-level function or class only runs when invoked: callee position
  // (`f()`, `new C()`, `f`...``, through parens), invoked through a member
  // (`init.call(...)`), or passed into another call (`forEach(init)`), which may
  // run it at load. A bare property read (`Handler.name`) does not.
  const calledBy = node => {
    let inner = node, p = node.parent;
    while (ts.isParenthesizedExpression(p)) { inner = p; p = p.parent; }
    if ((ts.isCallExpression(p) || ts.isNewExpression(p)) && p.expression === inner) return true;
    if (ts.isTaggedTemplateExpression?.(p) && p.tag === inner) return true;
    if ((ts.isCallExpression(p) || ts.isNewExpression(p)) && p.arguments?.includes(inner)) return true;
    if (ts.isPropertyAccessExpression(p) && p.expression === inner
        && ts.isCallExpression(p.parent) && p.parent.expression === p) return true;
    return false;
  };
  const walk = (node, bound) => {
    if (eagerOnly && lazy(node)) {
      if (node.name && ts.isComputedPropertyName(node.name)) walk(node.name, bound);
      return;
    }
    // A class's own name is in scope inside its body (self-references never need an
    // outer declaration of the same name).
    if ((ts.isClassDeclaration(node) || ts.isClassExpression(node)) && node.name)
      bound = new Set([...bound, node.name.text]);
    // A computed member name is evaluated in the scope enclosing the member — the
    // member's own parameters and bindings are not yet in scope — so walk it first.
    let skipName = false;
    if (SCOPED(node)) {
      if (node.name && ts.isComputedPropertyName(node.name)) { walk(node.name, bound); skipName = true; }
      bound = new Set([...bound, ...localBindings(node)]);
    }
    if (ts.isIdentifier(node) && isReference(node) && !bound.has(node.text)) {
      const p = node.parent;
      if (calledBy(node)) calls.add(node.text);
      if ((ts.isBinaryExpression(p) && [ts.SyntaxKind.EqualsToken, ts.SyntaxKind.PlusEqualsToken, ts.SyntaxKind.MinusEqualsToken,
          ts.SyntaxKind.AsteriskEqualsToken, ts.SyntaxKind.SlashEqualsToken].includes(p.operatorToken.kind) && lhs(p.left) === node)
        || ((ts.isPrefixUnaryExpression(p) || ts.isPostfixUnaryExpression(p)) && [ts.SyntaxKind.PlusPlusToken, ts.SyntaxKind.MinusMinusToken].includes(p.operator))) {
        writes.add(node.text);
      } else {
        needs.add(node.text);
      }
    }
    ts.forEachChild(node, child => { if (!(skipName && child === node.name)) walk(child, bound); });
  };
  walk(statement, new Set());
  // `export {x}`/`export {x as pub}` (no module specifier) reads the local `x`: if
  // the alias is kept but `x`'s declaration is dropped the module cannot load.
  if (ts.isExportDeclaration(statement) && statement.exportClause && !statement.moduleSpecifier)
    for (const el of statement.exportClause.elements) needs.add((el.propertyName ?? el.name).text);
  return { needs, writes, calls };
}

function importedNames(statement) {
  const names = new Set();
  const bindings = ts.isImportDeclaration(statement) ? statement.importClause?.namedBindings : statement.exportClause;
  if (bindings && (ts.isNamedImports(bindings) || ts.isNamedExports(bindings))) {
    for (const element of bindings.elements) names.add((element.propertyName ?? element.name).text);
  }
  names.delete("default");
  return [...names];
}

// Statements whose names `wanted` reaches through the same module: the target function and the
// declarations it transitively uses. Everything else (other functions, classes, one-off setup
// statements) is left out, so a construct the target doesn't call can't crash the run.
// Returns { keep, reason }: when the needed set writes to a name another statement also writes,
// the run can't be isolated without changing what the target sees, and that is a hard reason.
const GLOBALS = new Set(["undefined", "NaN", "Infinity", "globalThis", "arguments", "Math", "JSON",
  "Object", "Array", "Number", "String", "Boolean", "BigInt", "Map", "Set", "Promise", "Error",
  "TypeError", "RangeError", "SyntaxError", "EvalError", "URIError", "AggregateError", "RegExp",
  "Symbol", "Date", "Reflect", "Proxy", "WeakMap", "WeakSet", "WeakRef", "Intl", "console",
  "queueMicrotask", "setTimeout", "setInterval", "clearTimeout", "clearInterval", "structuredClone",
  "fetch", "atob", "btoa", "encodeURIComponent", "decodeURIComponent", "encodeURI", "decodeURI",
  "parseInt", "parseFloat", "isNaN", "isFinite", "ArrayBuffer", "DataView", "Uint8Array", "Int8Array",
  "Uint16Array", "Int16Array", "Uint32Array", "Int32Array", "Float32Array", "Float64Array",
  "BigInt64Array", "BigUint64Array", "SharedArrayBuffer", "Atomics", "FinalizationRegistry",
  "Buffer", "process", "require", "exports", "module", "__dirname", "__filename", "URL",
  "URLSearchParams", "TextEncoder", "TextDecoder", "AbortController", "AbortSignal", "Event",
  "EventTarget", "crypto", "performance", "localStorage", "global",
  // Browser globals — real references crash in Node exactly like real JavaScript, but a
  // `typeof window !== "undefined"` guard must still evaluate (to false) rather than
  // undeclare the whole module.
  "window", "document", "self", "navigator", "location", "history", "indexedDB",
  "customElements", "HTMLElement", "Worker", "requestAnimationFrame", "cancelAnimationFrame"]);

function isolate(statements, wanted) {
  const bound = statements.map(boundNames);
  const deps = statements.map(s => dependencies(s));
  const keep = statements.map(() => false);
  const seen = new Set();
  const kept = new Set();
  const queue = [...wanted];
  while (queue.length) {
    const name = queue.pop();
    if (!seen.has(name)) {
      seen.add(name);
      if (!statements.some((_, i) => bound[i].has(name))) {
        if (!GLOBALS.has(name))
          return { keep, reason: `${JSON.stringify(name)} is needed but is not declared at the module level or a known global` };
      } else {
        for (const i of statements.keys()) {
          if (bound[i].has(name) && !keep[i]) {
            keep[i] = true;
            bound[i].forEach(n => kept.add(n));
            // A write needs the name's declaration too: strict-mode assignment to a
            // dropped binding throws.
            for (const need of [...deps[i].needs, ...deps[i].writes]) queue.push(need);
          }
        }
      }
    }
    if (!queue.length) {
      // A dropped statement that mentions a kept name — a read, a call through it, a
      // property write — can change what the target sees (`TABLE.push(1)`,
      // `Object.freeze(CONFIG)`, `LIMITS.max = 5`, `registry.set(k, v)`). It runs in
      // real JavaScript, so it runs here too; if keeping it crashes the run the
      // import error is reported, never silently dropped.
      // A call to a module-level callable touches whatever that callable's body
      // touches, transitively (`init()` mutating TABLE); imports and globals are
      // not expanded, so a foreign `Schema.TaggedError(...)` still isolates.
      const callable = new Map();
      for (const [i, s] of statements.entries()) {
        const fn = ts.isFunctionDeclaration(s) || ts.isClassDeclaration(s)
          || (ts.isVariableStatement(s) && s.declarationList.declarations.some(d => d.initializer
            && (ts.isArrowFunction(d.initializer) || ts.isFunctionExpression(d.initializer))));
        if (fn) for (const n of bound[i]) callable.set(n, i);
      }
      // Only callee positions run a callable — a property read like `Handler.name`
      // or passing `init` as a value does not, so expansion starts from `calls`.
      const expand = seed => {
        const out = new Set(seed);
        const done = new Set(); // names already expanded through a callable
        const pending = [...out];
        while (pending.length) {
          const n = pending.pop();
          if (done.has(n)) continue;
          done.add(n);
          const i = callable.get(n);
          if (i === undefined) continue;
          for (const m of [...deps[i].needs, ...deps[i].writes, ...deps[i].calls]) {
            out.add(m);
            if (!done.has(m)) pending.push(m);
          }
        }
        return out;
      };
      for (const i of statements.keys()) {
        if (keep[i]) continue;
        // A `throw` executed at load aborts the module — it touches every target,
        // so it is kept; the resulting load failure reports as an infrastructure
        // failure, the honest result for a module that never initializes.
        if (eagerThrow(statements[i])) {
          keep[i] = true;
          bound[i].forEach(n => kept.add(n));
          for (const need of [...deps[i].needs, ...deps[i].writes]) queue.push(need);
          continue;
        }
        // A statement that binds names only counts if its init-time expressions touch a
        // kept name — a never-called function body reading it does not run at load.
        const d = bound[i].size ? dependencies(statements[i], true) : deps[i];
        const touched = [...d.needs, ...d.writes];
        if (![...expand(d.calls), ...touched].some(n => kept.has(n))) continue;
        keep[i] = true;
        bound[i].forEach(n => kept.add(n));
        for (const need of [...deps[i].needs, ...deps[i].writes]) queue.push(need);
      }
    }
  }
  return { keep, reason: null };
}

// Files reached by a target run for real. Anything else they import is replaced,
// so the comparison runs only code that was translated, and doesn't depend on
// packages being installed.
export function compile(root, files, imports, out, effects = [], needs = {}) {
  const realRoot = realpathSync(root);
  // An outside call is replaced by a stand-in that asks the test's world, wherever it is declared.
  const byName = new Map(effects.map(e => [e.call.split("::").at(-1), e]));
  const asksWorld = (name, e) => `export function ${name}(...args) { return globalThis.__proofciWorld(${JSON.stringify(e.id)}, args); }\n`;
  const reached = new Set(files);
  // A package's index can re-export a value from a file the translation reached. Such a name
  // is real, so it comes from that file, and only the rest are stubbed.
  const exported = new Map();
  for (const file of files) {
    const source = ts.createSourceFile(file, readFileSync(join(root, file), "utf8"), ts.ScriptTarget.ES2022, true);
    for (const statement of source.statements) {
      if (!ts.getModifiers?.(statement)?.some(m => m.kind === ts.SyntaxKind.ExportKeyword)) continue;
      if (ts.isVariableStatement(statement)) {
        for (const d of statement.declarationList.declarations) if (ts.isIdentifier(d.name)) exported.set(d.name.text, file);
      } else if (ts.isFunctionDeclaration(statement) && statement.name) exported.set(statement.name.text, file);
    }
  }
  let stubs = 0;
  const reasons = {};
  const transpiled = new Map();
  const parsedOf = file => {
    if (!transpiled.has(file)) {
      let js = ts.transpileModule(readFileSync(join(root, file), "utf8"), {
        compilerOptions: { target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ESNext, jsx: ts.JsxEmit.React },
      }).outputText;
      // A project function listed as an effect is never run: its declaration is replaced.
      for (const e of effects) {
        const [where, fn] = e.call.split("::");
        if (where !== file) continue;
        const found = ts.createSourceFile("out.mjs", js, ts.ScriptTarget.ES2022, true);
        for (const statement of [...found.statements].reverse()) {
          const declared = ts.isFunctionDeclaration(statement) ? statement.name?.text
            : ts.isVariableStatement(statement) ? statement.declarationList.declarations.map(d => d.name.getText())[0] : undefined;
          if (declared !== fn) continue;
          js = `${js.slice(0, statement.getStart(found))}${asksWorld(fn, e)}${js.slice(statement.end)}`;
        }
      }
      transpiled.set(file, js);
    }
    return ts.createSourceFile("out.mjs", transpiled.get(file), ts.ScriptTarget.ES2022, true);
  };
  // Seed each file's set from its own targets, then grow it by what kept statements in other
  // files import from this one: a helper imported by a target elsewhere must not be dropped.
  const wanted = new Map(Object.entries(needs).map(([f, names]) => [f, new Set(names)]));
  const importNeeds = (statement, required) => {
    // The names a kept `import`/`export ... from` reads from its resolved module — only the
    // ones actually required here, so an unused sibling binding can't pull a crashing
    // initializer back into the exporting module.
    const pairs = []; // [local/public name, source-module name]
    if (ts.isImportDeclaration(statement)) {
      const clause = statement.importClause;
      if (!clause) return [];
      if (clause.namedBindings && ts.isNamespaceImport(clause.namedBindings)) return { all: true };
      if (clause.name) pairs.push([clause.name.text, "default"]);
      clause.namedBindings?.elements.forEach(el => pairs.push([el.name.text, (el.propertyName ?? el.name).text]));
    } else {
      // `export {x} from`/`export {x as pub} from`: the public name is read here, the source
      // name (propertyName when present) is what the other module declares.
      if (!statement.exportClause) return { all: true }; // export *
      statement.exportClause.elements.forEach(el => pairs.push([el.name.text, (el.propertyName ?? el.name).text]));
    }
    return { names: pairs.filter(([local]) => required.has(local)).map(([, remote]) => remote), all: false };
  };
  for (let grew = true; grew;) {
    grew = false;
    for (const [file, want] of wanted) {
      if (reasons[file]) continue;
      const parsed = parsedOf(file);
      const { keep, reason } = isolate([...parsed.statements], [...want]);
      if (reason) { reasons[file] = reason; continue; }
      // Names this file requires: its wanted set plus whatever kept statements read.
      const required = new Set(want);
      parsed.statements.forEach((s, i) => {
        if (keep[i]) dependencies(s).needs.forEach(n => required.add(n));
      });
      for (const [i, statement] of parsed.statements.entries()) {
        if (!keep[i] || !statement.moduleSpecifier) continue;
        const resolved = imports[file]?.[statement.moduleSpecifier.text];
        const target = resolved && relative(realRoot, resolved);
        if (!target || !reached.has(target) || !wanted.has(target)) continue;
        const { names, all } = importNeeds(statement, required);
        const add = all ? [...exported.keys()].filter(n => exported.get(n) === target) : names;
        for (const n of add) if (!wanted.get(target).has(n)) { wanted.get(target).add(n); grew = true; }
      }
    }
  }
  for (const file of files) {
    let parsed = parsedOf(file);
    let js = transpiled.get(file);
    // Emit only what this file's targets reach: a construct they don't need (a class the
    // runtime can't evaluate, one-off setup code) can't crash the run.
    const wantedNames = [...(wanted.get(file) ?? [])];
    if (wantedNames.length) {
      const { keep, reason } = isolate([...parsed.statements], wantedNames);
      if (reason) { reasons[file] = reason; continue; }
      const kept = new Set();
      parsed.statements.forEach((s, i) => { if (keep[i]) boundNames(s).forEach(n => kept.add(n)); });
      const needed = new Set(wantedNames);
      // An export that names a dropped binding makes the module fail to load, so only exports
      // of kept names stay; `export *` hides its names and never stays.
      const exportNeeded = s => {
        if (ts.isExportAssignment(s)) return needed.has("default");
        if (!ts.isExportDeclaration(s) || !s.exportClause) return false;
        return s.exportClause.elements.some(el => s.moduleSpecifier ? needed.has(el.name.text) : kept.has((el.propertyName ?? el.name).text));
      };
      js = [...parsed.statements].filter((s, i) => keep[i] || exportNeeded(s)).map(s => s.getText(parsed)).join("\n");
      parsed = ts.createSourceFile("out.mjs", js, ts.ScriptTarget.ES2022, true);
      // A wanted name the file does not export (a private helper the comparison
      // needs) still has to be loadable: expose it.
      const exposed = new Set();
      for (const s of parsed.statements) {
        if (ts.getModifiers?.(s)?.some(m => m.kind === ts.SyntaxKind.ExportKeyword))
          boundNames(s).forEach(n => exposed.add(n));
        if (ts.isExportDeclaration(s) && s.exportClause)
          s.exportClause.elements.forEach(el => exposed.add(el.name.text));
        if (ts.isExportAssignment(s)) exposed.add("default");
      }
      const missing = wantedNames.filter(n => !exposed.has(n));
      if (missing.length) js += `\nexport { ${missing.join(", ")} };\n`;
    }
    const path = join(out, module_(file));
    mkdirSync(dirname(path), { recursive: true });
    let rewritten = js;
    const statements = parsed.statements.filter(s => s.moduleSpecifier).reverse();
    for (const statement of statements) {
      const specifier = statement.moduleSpecifier;
      const resolved = imports[file]?.[specifier.text];
      const target = resolved && relative(realRoot, resolved);
      let replacement;
      if (target && reached.has(target)) {
        replacement = posix.relative(dirname(module_(file)), module_(target));
      } else {
        const stub = `__stand_in_${stubs += 1}.mjs`;
        writeFileSync(join(out, stub), STAND_IN + importedNames(statement).map(n => byName.has(n)
          ? asksWorld(n, byName.get(n))
          : exported.has(n)
          ? `export { ${n} } from ${JSON.stringify(`./${module_(exported.get(n))}`)};\n`
          : `export { stub as ${n} };\n`).join(""));
        replacement = posix.relative(dirname(module_(file)), stub);
      }
      if (!replacement.startsWith(".")) replacement = `./${replacement}`;
      rewritten = `${rewritten.slice(0, specifier.getStart(parsed))}${JSON.stringify(replacement)}${rewritten.slice(specifier.end)}`;
    }
    writeFileSync(path, rewritten);
  }
  return reasons;
}

// A small deterministic generator for the world's behaviour: delays and which calls are rejected.
function chance(seed) {
  let state = seed >>> 0;
  return () => {
    state = (state + 0x6d2b79f5) >>> 0;
    let t = state;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
}

const MESSAGES = ["boom", "", "database down", "x y"];
// A rejection is an Error, or sometimes one of the built-in subclasses code tells apart with `instanceof`.
const ERRORS = ["Error", "Error", "TypeError", "RangeError"];
const text = value => `([${Array.from({ length: value.length }, (_, i) => value.charCodeAt(i)).join(", ")}] : Js.Str)`;

// Answers from a database are often empty or missing in the way that matters: an empty string is falsy
// but present. Random values rarely reach that, so some strings in an answer are emptied.
function emptied(type, value, random) {
  switch (type.kind) {
    case "string": return random() < 0.25 ? "" : value;
    case "array": return value.map(item => emptied(type.item, item, random));
    case "optional": return value == null ? value : emptied(type.inner, value, random);
    case "record": return Object.fromEntries(type.fields.map(f => [f.name, emptied(f.type, value[f.name], random)]));
    case "dict": return Object.fromEntries(Object.entries(value).map(([k, v]) => [k, emptied(type.value, v, random)]));
    default: return value;
  }
}

// Keys the runtime probes on any value it meets: `await` and Promise reads `then`,
// JSON.stringify reads `toJSON`, coercion reads `valueOf`/`toString`.
// A stand-in must not fabricate a call for one: a `then` that never settles hangs the run, and a
// `toJSON` that answers undefined erases a receiver's identity in the trace.
const PROBED = new Set(["then", "toJSON", "valueOf", "toString"]);

// Runs an async function in Node against stand-ins for its outside calls. Each call is answered
// from a random script (a value of the declared type, or a rejection), after a random number of
// turns of the event loop, so the real scheduler is exercised. Returns what happened.
// `strict` records a call to a method no declared effect covers — the equivalence run needs
// those in the trace, or a call the pull request stopped declaring would disappear silently.
export async function runAsync(fn, inputs, effects, seed, strict = false) {
  const random = chance(seed);
  // A handle is a stand-in object. A call on it, `h.method(...)`, is the outside call listed for its class
  // and that method, and it is answered like any other. Reading anything else from it gives `undefined`.
  const made = new Map();
  const trace = [];
  const proxify = x => {
    if (Array.isArray(x)) return x.map(proxify);
    if (x instanceof Map) return new Map([...x].map(([k, v]) => [k, proxify(v)]));
    if (x instanceof Set) return new Set([...x].map(proxify));
    if (x === null || typeof x !== "object") return x;
    if (x.__proofciHandle !== undefined) {
      if (!made.has(x.__proofciHandle)) {
        const target = { __proofciHandle: x.__proofciHandle, __class: x.__class };
        made.set(x.__proofciHandle, new Proxy(target, {
          get: (_, key) => {
            if (key in target) return target[key];
            const call = `${target.__class}#${key}`;
            const effect = typeof key === "string" && effects.find(e => e.call === call);
            if (effect) return (...args) => globalThis.__proofciWorld(effect.id, [made.get(target.__proofciHandle), ...args]);
            if (strict && typeof key === "string" && !PROBED.has(key)) {
              return (...args) => { trace.push({ id: call, args: args.map(a => text_(a)) }); };
            }
            return undefined;
          },
        }));
      }
      return made.get(x.__proofciHandle);
    }
    return Object.fromEntries(Object.entries(x).map(([k, v]) => [k, proxify(v)]));
  };
  const value = generator(seed + 7919);
  globalThis.__proofciWorld = (id, args) => new Promise((resolve, reject) => {
    const effect = effects.find(e => e.id === id);
    const answer = random() < 0.2
      ? { reject: MESSAGES[Math.floor(random() * MESSAGES.length)], kind: ERRORS[Math.floor(random() * ERRORS.length)] }
      : { value: proxify(emptied(effect.returns, value(effect.returns), random)) };
    trace.push({ id, args: effect.params.map((_, i) => args[i]), answer });
    const settle = () => (answer.reject !== undefined ? reject(new globalThis[answer.kind](answer.reject)) : resolve(answer.value));
    const turns = Math.floor(random() * 3);
    if (turns === 0) queueMicrotask(settle); else setTimeout(settle, turns - 1);
  });
  let outcome;
  try {
    outcome = { value: await fn(...proxify(inputs)) };
  } catch (error) {
    outcome = { error };
  }
  delete globalThis.__proofciWorld;
  return { outcome, trace };
}

// The oracle that replays Node's answers, and the check that the model asked the same questions.
function replay(trace, effects) {
  const op = id => `Proofci.Effects.Op.${effects.find(e => e.id === id).lean}`;
  const answer = (effect, a) => (a.reject !== undefined
    ? `Js.Answer.reject ⟨${text(a.kind)}, ${text(a.reject)}⟩`
    : `Js.Answer.value ${term(effect.returns, a.value)}`);
  const arms = trace.map((call, i) => {
    const effect = effects.find(e => e.id === call.id);
    return `| ${i}, ${op(call.id)} => ${answer(effect, call.answer)}`;
  });
  const oracle = `(fun op _ hist => match hist.length, op with ${arms.join(" ")} | _, _ => Js.Answer.reject ⟨${text("Error")}, ${text("the test's world has no more answers")}⟩)`;
  const checks = trace.map((call, i) => {
    const effect = effects.find(e => e.id === call.id);
    const terms = effect.params.map((type, j) => term(type, call.args[j]));
    if (terms.includes(undefined)) return undefined;
    const arg = terms.length === 0 ? "()" : terms.length === 1 ? terms[0] : `(${terms.join(", ")})`;
    return `(match e${i} with | ⟨${op(call.id)}, a, _⟩ => decide (a = ${arg}) | _ => false)`;
  });
  if (checks.includes(undefined)) return undefined;
  const pattern = `[${trace.map((_, i) => `e${i}`).join(", ")}]`;
  const trace_ = `(fun h => match h with | ${pattern} => ${checks.length ? checks.join(" && ") : "true"} | _ => false)`;
  return { oracle, trace: trace_ };
}

export async function differential({ root, out, module, signatures, files, imports = {}, cases = 200, effects = [], literals = {} }) {
  const compiled = join(out, "js");
  // A call on an object (`Class#method`) has no declaration to replace: the object is the stand-in.
  const named = effects.filter(e => e.call.includes("::"));
  const names = named.map(e => e.call.split("::").at(-1));
  const ambiguous = new Set(names.filter((n, i) => names.indexOf(n) !== i));
  // Per file, the names runs need: each module emits only the targets' transitive dependencies.
  const needs = {};
  for (const signature of Object.values(signatures)) (needs[signature.file] ??= []).push(signature.name);
  const isolated = compile(root, files, imports, compiled, named.filter(e => !ambiguous.has(e.call.split("::").at(-1))), needs);
  const leanOut = openSync(join(out, "Differential.lean"), "w");
  const emit = line => writeSync(leanOut, line + "\n");
  [`import ${module}`, ...(signatures && Object.values(signatures).some(s => s.async) ? ["import ProofciAsync"] : []),
    "open Aeneas Aeneas.Std Result", ""].forEach(emit);
  const witnessOut = openSync(join(out, "inputs.json"), "w");
  writeSync(witnessOut, "{");
  let openTarget = null;
  const witness = (target, args) => {
    if (openTarget !== target) {
      writeSync(witnessOut, `${openTarget === null ? "" : "],"}${JSON.stringify(target)}:[`);
      openTarget = target;
    } else writeSync(witnessOut, ",");
    writeSync(witnessOut, JSON.stringify(args));
  };
  const skipped = [];
  const labels = [];
  let seed = 1;
  for (const [target, signature] of Object.entries(signatures)) {
    if (!signature.exported) { skipped.push(`${target}: not exported`); continue; }
    if (isolated[signature.file]) { skipped.push(`${target}: ${isolated[signature.file]}`); continue; }
    // A generic function is run at `number` for each type parameter, when its bound allows that.
    const generics = [];
    JSON.stringify(signature, (k, v) => { if (k === "declared") return undefined; if (v?.kind === "generic") generics.push(v); return v; });
    if (generics.some(g => !g.numbers)) { skipped.push(`${target}: generic with a bound that \`number\` doesn't meet`); continue; }
    const typeArgs = [...new Set(generics.map(g => g.lean))].map(g => `(${g} := Js.Num) `).join("");
    // Only the target's dependencies were emitted; if the module still fails to load, that is
    // this target's failure, not everyone's.
    const loaded = await import(pathToFileURL(join(compiled, module_(signature.file))))
      .catch(error => { skipped.push(`${target}: the module could not be run: ${error?.message ?? error}`); return null; });
    if (!loaded) continue;
    const fn = loaded[signature.name];
    const value = generator(seed++, literals[target] ?? {});
    if (signature.async) {
      if ([...ambiguous].length) { skipped.push(`${target}: two effects have the same function name`); continue; }
      for (let index = 0; index < cases; index += 1) {
        const inputs = signature.params.map(value);
        const { outcome, trace } = await runAsync(fn, structuredClone(inputs), effects, seed * 1000 + index);
        let expected;
        if ("value" in outcome) {
          const t = term(signature.result, outcome.value);
          if (t !== undefined) expected = `(Js.Settled.fulfilled ${t})`;
        } else if (outcome.error instanceof Error) {
          expected = `(Js.Settled.rejected ⟨${text(outcome.error.name)}, ${text(outcome.error.message)}⟩)`;
        }
        const args = signature.params.map((type, i) => term(type, inputs[i]));
        const run = replay(trace, effects);
        labels.push(`${target} ${show(inputs)}`);
        if (args.includes(undefined) || !run) { emit(`#eval IO.println "PROOFCI_DIFF failed ${labels.length - 1}"`); continue; }
        witness(target, args);
        emit(`#eval Js.agreeAsync "${labels.length - 1}" (_root_.${signature.lean} ${typeArgs}${args.join(" ")} ${run.oracle} ([] : Proofci.Effects.world.Hist)) `
          + `${expected === undefined ? "none" : `(some ${expected})`} ${run.trace}`);
      }
      continue;
    }
    for (let index = 0; index < cases; index += 1) {
      const inputs = signature.params.map(value);
      let expected, threw = false;
      try {
        expected = term(signature.result, fn(...structuredClone(inputs)));
      } catch {
        threw = true;
      }
      const args = signature.params.map((type, i) => term(type, inputs[i]));
      labels.push(`${target} ${show(inputs)}`);
      if (args.includes(undefined)) { emit(`#eval IO.println "PROOFCI_DIFF failed ${labels.length - 1}"`); continue; }
      witness(target, args);
      emit(`#eval Js.agree "${labels.length - 1}" (_root_.${signature.lean} ${typeArgs}${args.join(" ")}) `
        + (expected === undefined ? "none" : `(some ${expected})`) + ` ${threw}`);
    }
  }
  writeSync(witnessOut, `${openTarget === null ? "" : "]"}}`);
  closeSync(leanOut); closeSync(witnessOut);
  writeFileSync(join(out, "cases.json"), JSON.stringify(labels));
  return { skipped };
}

// The resolution settings the checkout's own `tsconfig.json` declares — `baseUrl` and
// `paths`. Only the canonical file counts: a test config (`tsconfig.jest.json` and the
// like) can point imports at mocks, which are not what production resolves.
function declaredConfig(dir) {
  const path = join(dir, "tsconfig.json");
  if (!existsSync(path)) return {};
  return ts.readConfigFile(path, p => readFileSync(p, "utf8")).config?.compilerOptions ?? {};
}

// Module-resolution options for one side of the comparison. Both sides resolve under the
// protected checkout's configuration — its workspace `paths` mapping (via `protectedPaths`,
// like the translator) plus the `baseUrl` and `paths` aliases its tsconfig declares —
// applied to that side's own tree, so a specifier the real build resolves never becomes a
// stand-in on one side only. The policy mapping wins any key it also declares.
function sideOptions(policyRepo, policyPackage, repository, packageRoot) {
  const options = { moduleResolution: ts.ModuleResolutionKind.Bundler,
    paths: protectedPaths(policyRepo, repository), allowImportingTsExtensions: true };
  const pkg = declaredConfig(policyPackage);
  const packageLevel = pkg.baseUrl !== undefined || pkg.paths !== undefined;
  const conf = packageLevel ? pkg : declaredConfig(policyRepo);
  const anchor = packageLevel ? packageRoot : repository;
  const pathsBase = join(anchor, typeof conf.baseUrl === "string" ? conf.baseUrl : ".");
  if (typeof conf.baseUrl === "string") options.baseUrl = pathsBase;
  for (const [pattern, targets] of Object.entries(conf.paths ?? {})) {
    if (pattern in options.paths || !Array.isArray(targets)) continue;
    options.paths[pattern] = targets.map(t => join(pathsBase, t));
  }
  return options;
}

const resolveIn = options => (spec, containing) => {
  const { resolvedModule } = ts.resolveModuleName(spec, containing, options, ts.sys);
  if (!resolvedModule) return undefined;
  const abs = realpathSync(resolvedModule.resolvedFileName);
  // Package code and declaration files stay stand-ins, exactly as on the candidate side.
  return abs.includes("/node_modules/") || abs.endsWith(".d.ts") ? undefined : abs;
};

// The .ts sources under a directory, skipping what is not shipped package code.
function sourceFiles(dir) {
  const out = [];
  const walk = d => {
    for (const e of readdirSync(d, { withFileTypes: true })) {
      if (e.name === "node_modules" || e.name === "dist" || e.name === "build" || e.name.startsWith(".")) continue;
      const path = join(d, e.name);
      if (e.isDirectory()) walk(path);
      else if (/\.(ts|tsx|mts|cts)$/.test(e.name) && !e.name.endsWith(".d.ts")) out.push(path);
    }
  };
  walk(dir);
  return out;
}

// Top-level constructs whose body references the matched identifiers: functions
// (isolatable) and class members (not — a method needs its class, which the run
// cannot rebuild).
function referencing(source, matches) {
  const hits = [];
  const mentions = node => {
    let hit = false;
    const visit = n => {
      if (hit) return;
      if (ts.isIdentifier(n) && matches(n)) hit = true;
      else n.forEachChild(visit);
    };
    visit(node);
    return hit;
  };
  const memberName = m => m.name?.getText(source);
  for (const s of source.statements) {
    if (ts.isFunctionDeclaration(s) && s.name && s.body && mentions(s.body))
      hits.push({ name: s.name.text, kind: "function", node: s, text: s.getText(source) });
    else if (ts.isVariableStatement(s)) {
      for (const d of s.declarationList.declarations)
        if (ts.isIdentifier(d.name) && d.initializer
            && (ts.isArrowFunction(d.initializer) || ts.isFunctionExpression(d.initializer))
            && mentions(d.initializer))
          hits.push({ name: d.name.text, kind: "function", node: d.initializer, text: s.getText(source) });
    } else if (ts.isClassDeclaration(s)) {
      for (const m of s.members)
        if ((ts.isMethodDeclaration(m) || ts.isPropertyDeclaration(m)) && mentions(m))
          hits.push({ name: `${s.name?.text ?? "?"}#${memberName(m)}`, kind: "member", node: m, text: m.getText(source) });
    }
  }
  return hits;
}

// The local names under which a file's imports reach `file::name`: named imports
// (aliases included), namespace imports, and either resolved through a barrel —
// a file re-exporting the target.
function localNames(source, abs, target, name, resolve) {
  const names = new Set(), namespaces = new Map();
  for (const s of source.statements) {
    if (!ts.isImportDeclaration(s) || !s.moduleSpecifier) continue;
    const spec = resolve(s.moduleSpecifier.text, abs);
    if (!spec) continue;
    // `null` for a direct import of the target; otherwise the barrel's map of
    // exported name -> the name it was declared under in the target file.
    let reExported = spec === target ? null : new Map();
    const moduleAliases = new Set();   // outer names `export * as ns` binds to the module
    if (reExported) {
      let barrel;
      try { barrel = ts.createSourceFile(spec, readFileSync(spec, "utf8"), ts.ScriptTarget.ES2022, true); }
      catch { continue; }
      for (const d of barrel.statements) {
        if (!ts.isExportDeclaration(d) || !d.moduleSpecifier || resolve(d.moduleSpecifier.text, spec) !== target) continue;
        if (!d.exportClause) { reExported = "*"; break; }        // `export *` passes names through
        if (ts.isNamespaceExport(d.exportClause)) {              // `export * as ns` names the module
          reExported.set(d.exportClause.name.text, name);
          moduleAliases.add(d.exportClause.name.text);
          continue;
        }
        for (const el of d.exportClause.elements) reExported.set(el.name.text, (el.propertyName ?? el.name).text);
      }
      if (reExported !== "*" && !reExported.size) continue;
    }
    const clause = s.importClause;
    if (!clause?.namedBindings) continue;
    if (ts.isNamedImports(clause.namedBindings))
      for (const el of clause.namedBindings.elements) {
        const imported = (el.propertyName ?? el.name).text;
        // Importing a module alias is not importing the target: only `ns.<name>`
        // property uses reach it, so it goes to the namespace matcher.
        if (moduleAliases.has(imported)) { namespaces.set(el.name.text, new Set([name])); continue; }
        const reached = reExported === null || reExported === "*" ? imported === name
          : reExported.get(imported) === name;
        if (reached) names.add(el.name.text);
      }
    if (ts.isNamespaceImport(clause.namedBindings)) {
      const props = reExported === null || reExported === "*" ? [name]
        : [...reExported].filter(([, inner]) => inner === name).map(([outer]) => outer);
      namespaces.set(clause.namedBindings.name.text, new Set(props));
    }
  }
  return { names, namespaces };
}

// The files in the repository that call `file::name` — same-file users, direct and
// aliased imports, namespace calls and barrels. `inside` marks callers in the
// target's own package; a caller outside it can be named but not isolated.
function callersOf(packageRoot, repository, file, name, resolve) {
  const realRoot = realpathSync(packageRoot), realRepo = realpathSync(repository);
  const target = realpathSync(join(realRoot, file));
  const found = [];
  for (const abs of sourceFiles(realRepo)) {
    const inside = abs === target || abs.startsWith(realRoot + "/");
    const rel = inside ? relative(realRoot, abs) : relative(realRepo, abs);
    const source = ts.createSourceFile(rel, readFileSync(abs, "utf8"), ts.ScriptTarget.ES2022, true,
      rel.endsWith(".tsx") ? ts.ScriptKind.TSX : ts.ScriptKind.TS);
    const { names, namespaces } = abs === target
      ? { names: new Set([name]), namespaces: new Map() }
      : localNames(source, abs, target, name, resolve);
    if (!names.size && !namespaces.size) continue;
    const matches = id => {
      if (names.has(id.text)) return isReference(id);
      const parent = id.parent;
      return ts.isPropertyAccessExpression(parent) && parent.name === id
        && ts.isIdentifier(parent.expression)
        && (namespaces.get(parent.expression.text)?.has(id.text) ?? false);
    };
    for (const hit of referencing(source, matches)) found.push({ file: rel, abs, inside, ...hit });
  }
  return found;
}

// The top-level declaration `name` has in `file` inside `root`, with its text —
// the "did this exist, and did its body change" key for the base side.
function baseDecl(root, file, name) {
  const path = join(root, file);
  if (!existsSync(path)) return undefined;
  const source = ts.createSourceFile(file, readFileSync(path, "utf8"), ts.ScriptTarget.ES2022, true);
  for (const s of source.statements) {
    if (ts.isFunctionDeclaration(s) && s.name?.text === name) return { node: s, text: s.getText(source) };
    if (ts.isVariableStatement(s))
      for (const d of s.declarationList.declarations)
        if (ts.isIdentifier(d.name) && d.name.text === name && d.initializer
            && (ts.isArrowFunction(d.initializer) || ts.isFunctionExpression(d.initializer)))
          return { node: s, text: s.getText(source) };
    if (ts.isClassDeclaration(s))
      for (const m of s.members)
        if ((ts.isMethodDeclaration(m) || ts.isPropertyDeclaration(m))
            && `${s.name?.text ?? "?"}#${m.name?.getText(source)}` === name)
          return { node: m, text: m.getText(source) };
  }
  return undefined;
}

// A caller's signature is synthesized from its annotations: scalars map to the
// input kinds the translator's signatures use, arrays and `T | null`-style unions
// keep their shape, and anything else falls back to the generic numbers.
function paramKinds(fn) {
  const describe = t => {
    if (!t) return { kind: "generic" };
    if (t.kind === ts.SyntaxKind.NumberKeyword) return { kind: "number" };
    if (t.kind === ts.SyntaxKind.BooleanKeyword) return { kind: "boolean" };
    if (t.kind === ts.SyntaxKind.BigintKeyword) return { kind: "bigint" };
    if (t.kind === ts.SyntaxKind.StringKeyword) return { kind: "string" };
    if (ts.isArrayTypeNode(t)) return { kind: "array", item: describe(t.elementType) };
    if (ts.isTypeOperatorNode(t) && ts.isArrayTypeNode(t.type))
      return { kind: "array", item: describe(t.type.elementType) };        // readonly T[]
    if (ts.isTypeReferenceNode(t) && ["Array", "ReadonlyArray"].includes(t.typeName.getText()))
      return { kind: "array", item: describe(t.typeArguments?.[0]) };
    if (ts.isUnionTypeNode(t)) {
      const nothing = x => (ts.isLiteralTypeNode(x) && x.literal.kind === ts.SyntaxKind.NullKeyword)
        || x.kind === ts.SyntaxKind.UndefinedKeyword
        || (ts.isTypeReferenceNode(x) && x.typeName.getText() === "undefined");
      const rest = t.types.filter(x => !nothing(x)), nullish = t.types.filter(nothing);
      if (rest.length === 1 && nullish.length)
        return { kind: "optional", nothing: nullish.some(ts.isLiteralTypeNode) ? "null" : "undefined",
          inner: describe(rest[0]) };
    }
    return { kind: "generic" };
  };
  return fn.parameters.map(p => {
    const described = describe(p.type);
    return p.initializer && described.kind !== "optional"
      ? { kind: "optional", nothing: "undefined", inner: described }
      : described;
  });
}

const isAsyncFn = node => (node.modifiers ?? []).some(m => m.kind === ts.SyntaxKind.AsyncKeyword)
  || /^\s*Promise\s*</.test(node.type?.getText() ?? "");

// The files a target's file reaches through its imports, and each file's specifier map.
// `imports` may carry the translator's resolutions for the candidate side; specifiers it
// could not resolve are filled here under the same rules. Base checkouts don't go through
// the translator at all, so their map is built whole.
function walkModules(root, entries, resolve, imports = {}) {
  const realRoot = realpathSync(root);
  const files = [], seen = new Set(), queue = [...entries];
  while (queue.length) {
    const file = queue.pop();
    if (seen.has(file)) continue;
    seen.add(file);
    files.push(file);
    const source = ts.createSourceFile(file, readFileSync(join(root, file), "utf8"), ts.ScriptTarget.ES2022, true);
    const specifiers = imports[file] ??= {};
    for (const statement of source.statements) {
      const spec = statement.moduleSpecifier?.text;
      if (!spec || specifiers[spec] !== undefined) continue;
      const abs = resolve(spec, join(root, file));
      if (!abs) continue;
      specifiers[spec] = abs;
      queue.push(relative(realRoot, abs));
    }
  }
  return { files, imports };
}

// Every .mjs a compile emitted, relative path -> text.
function emitted(dir) {
  const all = {};
  const walk = sub => {
    for (const entry of readdirSync(join(dir, sub), { withFileTypes: true })) {
      const path = join(sub, entry.name);
      if (entry.isDirectory()) walk(path);
      else if (entry.name.endsWith(".mjs")) all[path] = readFileSync(join(dir, path), "utf8");
    }
  };
  walk(".");
  return all;
}

// A call result (or effect-world outcome) as text: the difference report shows TypeScript values.
const text_ = v => {
  try { return show(v); } catch { return "<unserializable>"; }
};
const syncOutcome = (fn, inputs) => {
  try { return `returned ${text_(fn(...structuredClone(inputs)))}`; }
  catch (error) { return `threw ${error?.name ?? "Error"}: ${error?.message ?? error}`; }
};
const asyncOutcome = ({ outcome, trace }) => JSON.stringify({
  calls: trace.map(c => [c.id, c.args]),
  result: "value" in outcome ? `fulfilled ${text_(outcome.value)}` : `rejected ${outcome.error?.name ?? "Error"}: ${outcome.error?.message ?? outcome.error}`,
});

// The refactor-equivalence check: for every PR target that the protected base already had,
// run the base version and the PR version on the same generated inputs. Each differing input
// is reported; a target the base cannot supply or run counts as uncompared (fail closed).
export async function equivalence({ root, out, base, repository, baseRepository, signatures, files, imports = {}, cases = 200, effects = [], literals = {} }) {
  const named = effects.filter(e => e.call.includes("::"));
  const names = named.map(e => e.call.split("::").at(-1));
  const ambiguous = new Set(names.filter((n, i) => names.indexOf(n) !== i));
  const usable = named.filter(e => !ambiguous.has(e.call.split("::").at(-1)));
  // Base side: which PR targets existed there — on the base source, not the base
  // manifest, so a first adoption compares too — and which file declares each.
  const results = {}, wanted = {}, headNeeds = {}, compare = {};
  const policyRepo = baseRepository ?? base;
  const headResolve = resolveIn(sideOptions(policyRepo, base, repository ?? root, root));
  const baseResolve = resolveIn(sideOptions(policyRepo, base, baseRepository ?? base, base));
  for (const [target, signature] of Object.entries(signatures)) {
    (headNeeds[signature.file] ??= []).push(signature.name);
    const path = join(base, signature.file);
    const declared = existsSync(path)
      && ts.createSourceFile(signature.file, readFileSync(path, "utf8"), ts.ScriptTarget.ES2022, true)
        .statements.some(s => boundNames(s).has(signature.name));
    if (!declared) { results[target] = { state: "new" }; continue; }
    (wanted[signature.file] ??= []).push(signature.name);
    results[target] = { state: "same" };
    compare[target] = signature;
  }
  // A target the base never declared is new code — but an extraction may have moved an
  // existing function's logic into it. Each base-declared function that now calls it and
  // whose body changed is compared base-against-PR; one that cannot be isolated (a class
  // member, say) is reported instead of silently skipped.
  // Two functions can print to the same `file::name` key — a caller outside the package
  // carries its repository-relative path, which can match a key inside it. Reporting one
  // under the other's name would hide whichever came second, so a real collision is
  // reported instead.
  const reported = new Map(Object.keys(results).map(k => [k, null]));
  for (const [target, signature] of Object.entries(signatures)) {
    if (results[target].state !== "new") continue;
    for (const caller of callersOf(root, repository ?? root, signature.file, signature.name, headResolve)) {
      const key = `${caller.file}::${caller.name}`;
      if (key in results) {
        if (reported.get(key) === caller.abs) continue;      // one caller, several targets
        // A clean-looking entry under a different file's name gets marked: its caller
        // could not be compared, and printing it under the same key would hide that.
        // An entry already flagged (differ, uncomparable, a target) stays — it is
        // already in front of the reader.
        if (reported.get(key) !== null && results[key].state === "same") {
          results[key] = { state: "uncomparable", for: target,
            reason: `${key} calls the new ${target}, but another function is already reported under that name` };
          reported.set(key, caller.abs);
        }
        continue;
      }
      reported.set(key, caller.abs);
      const before = baseDecl(caller.inside ? base : (baseRepository ?? base), caller.file, caller.name);
      if (!before) continue;                                // the caller itself is new
      if (caller.kind !== "function" || !caller.inside) {
        results[key] = { state: "uncomparable", for: target,
          reason: `${key} calls the new ${target}, but ` + (caller.kind !== "function"
            ? "is a class member — only top-level functions can be isolated"
            : "is outside the package — only callers inside it can be isolated") };
        continue;
      }
      if (before.text === caller.text) continue;            // its body did not move
      results[key] = { state: "same", for: target };
      compare[key] = { file: caller.file, name: caller.name,
        params: paramKinds(caller.node), async: isAsyncFn(caller.node), exported: true };
      (wanted[caller.file] ??= []).push(caller.name);
      (headNeeds[caller.file] ??= []).push(caller.name);
    }
  }
  if (!Object.keys(wanted).length) return { equivalence: results };
  const walk = walkModules(base, Object.keys(wanted), baseResolve);
  // The translator's import map stands where it resolved; specifiers it could not are
  // filled under the same rules, and the files they lead to join the emitted set.
  const headImports = {};
  for (const [file, map] of Object.entries(imports)) headImports[file] = { ...map };
  const headWalk = walkModules(root, Object.keys(headNeeds), headResolve, headImports);
  const headDir = join(out, "js"), baseDir = join(out, "js-base");
  const headReasons = compile(root, [...new Set([...files, ...headWalk.files])], headImports, headDir, usable, headNeeds);
  const baseReasons = compile(base, walk.files, walk.imports, baseDir, usable, wanted);
  // Identical emitted modules prove the refactor kept behaviour; nothing else to run.
  const headEmitted = emitted(headDir), baseEmitted = emitted(baseDir);
  if (Object.keys(headEmitted).length === Object.keys(baseEmitted).length
    && Object.entries(headEmitted).every(([f, t]) => baseEmitted[f] === t)) return { equivalence: results };
  let seed = 1;
  for (const [target, signature] of Object.entries(compare)) {
    const entry = results[target];
    if (!entry || entry.state === "new") continue;
    if (!signature.exported) { results[target] = { state: "uncomparable", reason: `${target} is not exported` }; continue; }
    if (headReasons[signature.file]) { results[target] = { state: "uncomparable", reason: `${target}: ${headReasons[signature.file]}` }; continue; }
    if (baseReasons[signature.file]) { results[target] = { state: "uncomparable", reason: `${target} on the base: ${baseReasons[signature.file]}` }; continue; }
    const [headLoaded, baseLoaded] = await Promise.all([
      import(pathToFileURL(join(headDir, module_(signature.file))))
        .catch(error => `the pull request's module could not be run: ${error?.message ?? error}`),
      import(pathToFileURL(join(baseDir, module_(signature.file))))
        .catch(error => `the base module could not be run: ${error?.message ?? error}`),
    ]);
    if (typeof headLoaded === "string") { results[target] = { state: "uncomparable", reason: `${target}: ${headLoaded}` }; continue; }
    if (typeof baseLoaded === "string") { results[target] = { state: "uncomparable", reason: `${target}: ${baseLoaded}` }; continue; }
    const headFn = headLoaded[signature.name], baseFn = baseLoaded[signature.name];
    if (typeof headFn !== "function" || typeof baseFn !== "function") {
      results[target] = { state: "uncomparable", reason: `${target} no longer exposes a callable function` };
      continue;
    }
    if (signature.async && ambiguous.size) { results[target] = { state: "uncomparable", reason: `${target}: two effects have the same function name` }; continue; }
    const value = generator(seed++, literals[target] ?? {});
    const differences = [];
    let count = 0;
    for (let index = 0; index < cases; index += 1) {
      const inputs = signature.params.map(value);
      let headText, baseText;
      if (signature.async) {
        const caseSeed = seed * 1000 + index;
        // The effect world is a process-global stand-in; the two runs must not overlap.
        const b = await runAsync(baseFn, structuredClone(inputs), effects, caseSeed, true);
        const h = await runAsync(headFn, structuredClone(inputs), effects, caseSeed, true);
        baseText = asyncOutcome(b); headText = asyncOutcome(h);
      } else {
        // A caller can return a promise without `async` on its signature: settle it,
        // or the two handles compare equal whatever they resolve to.
        const outcome = async fn => {
          try {
            const v = fn(...structuredClone(inputs));
            // A promise reports `resolved` — wrapping a value changes what the caller's
            // consumers receive even when it settles to the same result.
            return v?.then ? `resolved ${text_(await v)}` : `returned ${text_(v)}`;
          }
          catch (error) { return `threw ${error?.name ?? "Error"}: ${error?.message ?? error}`; }
        };
        baseText = await outcome(baseFn); headText = await outcome(headFn);
      }
      if (baseText === headText) continue;
      count += 1;
      if (differences.length < 5) differences.push(`${target}(${inputs.map(text_).join(", ")}) — base ${baseText}, pull request ${headText}`);
    }
    results[target] = count ? { state: "differ", count, differences, for: entry.for } : entry;
  }
  return { equivalence: results };
}

if (process.argv[1]?.endsWith("differential.mjs")) {
  const config = JSON.parse(readFileSync(process.argv[2], "utf8"));
  const run = config.base === undefined ? differential : equivalence;
  console.log(JSON.stringify(await run(config)));
}
