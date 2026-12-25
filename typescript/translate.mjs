// Translates a checked subset of TypeScript into Lean, in the shape Aeneas uses
// for Rust: every function returns `Result T`, so the same proof tools apply.
//
// A construct that isn't understood is rejected, never approximated, and only
// what the target functions reach has to be in the subset. This program reads
// source files and type-checks them. It never runs them.
//
// Usage: node translate.mjs <config.json>
//   config: { root, module, targets: ["src/ledger.ts::transfer"], out }
// Writes <out>/<module>.lean and prints a JSON result on stdout.

import { existsSync, readFileSync, realpathSync, writeFileSync } from "node:fs";
import { createHash } from "node:crypto";
import { dirname, join, relative, sep } from "node:path";
import ts from "typescript";
import { protectedPaths } from "./paths.mjs";
import { createHazards } from "./hazard.mjs";
import { narrowedSources, narrowingProblem, withSources } from "./narrow.mjs";
import { withHint } from "./hints.mjs";
import { parseRegex } from "./regex.mjs";
import { UNKNOWN_CLASSES } from "./shrink-core.mjs";
import { REFUSED as EFFECT_REFUSED, COMBINATORS as EFFECT_COMBINATORS, refuseEffect, effectMember, effectFnOf, effectTypeOf, taggedErrorOf, SCHEMA_FIELDS, effectPackageMember, refusePackageMember, effectIntegrity, serviceHandle, serviceTagOf, serviceTagOfType, serviceTypeOf, SCHEMA_OPS, SCHEMA_REFUSED, refuseSchemaMember, OPTION_MEMBERS, effectOptionOf } from "./effect.mjs";
import { remedaHelperFile } from "./remeda.mjs";
import { bignumberTypeOf, bignumberCtorOf, mathbnClassOf, mathbnSemantics, bignumberIntegrity, bignumberMethod, STATICS as BN_STATICS, RMODE_VALUES, rmodeOf, refuseBignumber } from "./bignumber.mjs";

export class Unsupported extends Error {}

// Every word Lean reads as syntax once Aeneas is imported, so that `name` can still
// be a field. `lean-tokens.json` is Lean's token table; regenerate it when Aeneas
// changes (see docs/development.md). Words listed below it aren't all tokens, but
// would change what the generated code means.
const LEAN_TOKENS = JSON.parse(readFileSync(new URL("./lean-tokens.json", import.meta.url), "utf8"));
const LEAN_KEYWORDS = new Set([...LEAN_TOKENS, "at", "by", "calc", "class", "deriving", "do", "else", "end", "export", "extends",
  "fun", "from", "have", "if", "import", "in", "infix", "instance", "let", "macro", "match", "mut", "namespace",
  "notation", "of", "open", "prefix", "private", "protected", "public", "section", "set_option", "show", "structure",
  "syntax", "then", "theorem", "this", "to", "try", "universe", "unless", "using", "variable", "where", "with",
  "abbrev", "axiom", "def", "example", "fix", "for", "forall", "inductive", "lemma", "mutual", "nomatch", "opaque",
  "return", "suffices", "termination_by", "decreasing_by", "Type", "Sort", "Prop", "true", "false", "none", "some"]);

// Translation reads `xs[i]` as possibly undefined. Most projects don't compile
// with that on, so their code is judged by what they do compile with, and a read
// the project assumes is present stops the model when it isn't.
const LENIENT = { noUncheckedIndexedAccess: false, exactOptionalPropertyTypes: false };

export const OPTIONS = {
  target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ESNext,
  moduleResolution: ts.ModuleResolutionKind.Bundler, strict: true, noEmit: true,
  noUncheckedIndexedAccess: true, exactOptionalPropertyTypes: true, noImplicitReturns: true,
  noFallthroughCasesInSwitch: true, skipLibCheck: true, allowJs: false, types: [],
  allowImportingTsExtensions: true,
};


const PROJECT_FILE = /\.[cm]?tsx?$/;
const COMPILER_SWITCH = /@ts-(ignore|expect-error|nocheck)/;
const SHADOW_EXTENSIONS = [".js", ".mjs", ".cjs", ".jsx"];
const ROUNDING = { floor: "floorDiv", ceil: "ceilDiv", trunc: "truncDiv" };
const ARITHMETIC = {
  [ts.SyntaxKind.PlusToken]: "add", [ts.SyntaxKind.MinusToken]: "sub", [ts.SyntaxKind.AsteriskToken]: "mul",
  [ts.SyntaxKind.SlashToken]: "div", [ts.SyntaxKind.PercentToken]: "rem",
};
const ORDER = {
  [ts.SyntaxKind.LessThanToken]: "<", [ts.SyntaxKind.LessThanEqualsToken]: "≤",
  [ts.SyntaxKind.GreaterThanToken]: ">", [ts.SyntaxKind.GreaterThanEqualsToken]: "≥",
};

const COMPOUND = {
  [ts.SyntaxKind.PlusEqualsToken]: ts.SyntaxKind.PlusToken, [ts.SyntaxKind.MinusEqualsToken]: ts.SyntaxKind.MinusToken,
  [ts.SyntaxKind.AsteriskEqualsToken]: ts.SyntaxKind.AsteriskToken, [ts.SyntaxKind.SlashEqualsToken]: ts.SyntaxKind.SlashToken,
  [ts.SyntaxKind.PercentEqualsToken]: ts.SyntaxKind.PercentToken,
};

const ONE = ts.factory.createNumericLiteral(1); // the step of `++` and `--`

const isUpdate = node => node.operator === ts.SyntaxKind.PlusPlusToken || node.operator === ts.SyntaxKind.MinusMinusToken;

// The type with only `undefined` removed (unlike `getNonNullableType`, this keeps `null`).
const withoutUndefined = (checker, type) => {
  if (type.flags & ts.TypeFlags.Undefined) return undefined;
  if (!type.isUnion()) return type;
  const parts = type.types.filter(t => !(t.flags & ts.TypeFlags.Undefined));
  if (parts.length === type.types.length) return type;
  return parts.length ? checker.getUnionType(parts) : undefined;
};

// Whether a union mentions both nullish values.
const hasNullAndUndefined = type => type.isUnion()
  && type.types.some(t => t.flags & ts.TypeFlags.Null)
  && type.types.some(t => t.flags & ts.TypeFlags.Undefined);

const MUTATING = new Set(["push", "pop", "shift", "unshift", "reverse", "sort", "splice", "fill", "copyWithin", "set", "add", "delete", "clear"]);

// Primitive-preserving operators in the positive error-initialization grammar.
// Assignment, `in`, `instanceof` and the comma operator are deliberately absent.
const ERROR_INIT_OPERATORS = new Set([
  ts.SyntaxKind.PlusToken, ts.SyntaxKind.MinusToken, ts.SyntaxKind.AsteriskToken, ts.SyntaxKind.SlashToken,
  ts.SyntaxKind.PercentToken, ts.SyntaxKind.AsteriskAsteriskToken, ts.SyntaxKind.LessThanToken,
  ts.SyntaxKind.LessThanEqualsToken, ts.SyntaxKind.GreaterThanToken, ts.SyntaxKind.GreaterThanEqualsToken,
  ts.SyntaxKind.EqualsEqualsToken, ts.SyntaxKind.ExclamationEqualsToken,
  ts.SyntaxKind.EqualsEqualsEqualsToken, ts.SyntaxKind.ExclamationEqualsEqualsToken,
  ts.SyntaxKind.AmpersandToken, ts.SyntaxKind.BarToken, ts.SyntaxKind.CaretToken,
  ts.SyntaxKind.LessThanLessThanToken, ts.SyntaxKind.GreaterThanGreaterThanToken,
  ts.SyntaxKind.GreaterThanGreaterThanGreaterThanToken,
  ts.SyntaxKind.AmpersandAmpersandToken, ts.SyntaxKind.BarBarToken, ts.SyntaxKind.QuestionQuestionToken,
]);

// What `node` writes to, if it is a write. A method call writes to its receiver.
const writeTarget = node => {
  if (ts.isBinaryExpression(node) && ts.isAssignmentOperator(node.operatorToken.kind)) return node.left;
  if ((ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node)) && isUpdate(node)) return node.operand;
  if (ts.isCallExpression(node) && ts.isPropertyAccessExpression(unwrap(node.expression))) {
    const callee = unwrap(node.expression);
    if (MUTATING.has(callee.name.text)) return callee.expression;
  }
  return undefined;
};

// The variable a write lands in: `x` for `x`, `x.y` and `x[i]`.
const rootOf = node => {
  node = unwrap(node);
  while (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node) || ts.isNonNullExpression(node)) {
    node = unwrap(node.expression);
  }
  return node;
};

// The bindings and object mutations in an assignment target. Destructuring
// assignment patterns are object/array literals in the TypeScript syntax tree.
const assignmentParts = target => {
  const bindings = [];
  const mutations = [];
  const visit = node => {
    node = unwrap(node);
    if (ts.isIdentifier(node)) {
      bindings.push(node);
      return;
    }
    if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node)) {
      mutations.push(node);
      return;
    }
    if (ts.isObjectLiteralExpression(node)) {
      for (const property of node.properties) {
        if (ts.isShorthandPropertyAssignment(property)) visit(property.name);
        else if (ts.isPropertyAssignment(property)) visit(property.initializer);
        else if (ts.isSpreadAssignment(property)) visit(property.expression);
      }
      return;
    }
    if (ts.isArrayLiteralExpression(node)) {
      for (const element of node.elements) {
        if (ts.isOmittedExpression(element)) continue;
        if (ts.isSpreadElement(element)) visit(element.expression);
        else if (ts.isBinaryExpression(element) && element.operatorToken.kind === ts.SyntaxKind.EqualsToken) visit(element.left);
        else visit(element);
      }
      return;
    }
    if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.EqualsToken) visit(node.left);
  };
  visit(target);
  return { bindings, mutations };
};

const name = text => {
  if (!/^[A-Za-z_][A-Za-z0-9_]*$/.test(text)) throw new Unsupported(`the name \`${text}\` has no Lean spelling yet`);
  return LEAN_KEYWORDS.has(text) ? `«${text}»` : text;
};

// A string literal used as a Lean constructor — an enum tag (`"approval-required"`)
// or a `kind` discriminant — spells as `_`-joined; `toJsStr` keeps the real text.
const ctor = text => name(text.replace(/[^A-Za-z0-9_]/g, "_").replace(/^(\d)/, "_$1"));

// A local with one of these names would change what the generated code means.
const RESERVED_LOCALS = new Set(["none", "some", "Js", "Result", "Aeneas", "Std", "Option", "Bool", "decide", "_root_"]);

const local = text => {
  if (RESERVED_LOCALS.has(text)) throw new Unsupported(`a variable can't be called \`${text}\` yet`);
  return name(text);
};

const BUILT_IN_ERRORS = /^(Range|Type|Syntax|Reference|URI|Eval)?Error$/;

const unwrap = node => {
  while (ts.isParenthesizedExpression(node)) node = node.expression;
  return node;
};

// Matches a Lean type that mentions `params` against a concrete one, filling in `found`.
// A generic record inside a description keeps its declared fields, not its instantiated ones,
// so a nested use doesn't repeat itself at every level.
function skeleton(t) {
  if (Array.isArray(t)) return t.map(skeleton);
  if (!t || typeof t !== "object") return t;
  const out = {};
  for (const [k, v] of Object.entries(t)) if (!(k === "fields" && t.declared)) out[k] = k === "declared" ? v : skeleton(v);
  return out;
}

function substitute(t, by) {
  if (Array.isArray(t)) return t.map(x => substitute(x, by));
  if (!t || typeof t !== "object") return t;
  if (t.kind === "generic") return by.get(t.lean) ?? t;
  const out = {};
  for (const [k, v] of Object.entries(t)) out[k] = k === "declared" ? v : k === "args" ? skeleton(substitute(v, by)) : substitute(v, by);
  return out;
}

function unify(pattern, target, params, found) {
  const tokens = text => text.match(/[()]|[^\s()]+/g) ?? [];
  const p = tokens(pattern), t = tokens(target);
  let j = 0;
  const term = () => {
    if (t[j] !== "(") return t[j++];
    const start = j;
    let depth = 0;
    do depth += t[j] === "(" ? 1 : t[j] === ")" ? -1 : 0; while (++j < t.length && depth > 0);
    return depth ? undefined : t.slice(start, j).join(" ").replace(/\( /g, "(").replace(/ \)/g, ")");
  };
  for (const token of p) {
    if (j >= t.length) return false;
    if (!params.has(token)) {
      if (token !== t[j++]) return false;
      continue;
    }
    const value = term();
    if (value === undefined || value === ")" || (found.has(token) && found.get(token) !== value)) return false;
    found.set(token, value);
  }
  return j === t.length;
}

export class Translator {
  constructor(root, targets, paths = {}, repository = root, assumes = [], effects = []) {
    this.root = realpathSync(root);
    this.repository = realpathSync(repository);
    this.files = [...new Set(targets.map(t => join(this.root, t.split("::")[0])))];
    for (const file of this.files) {
      if (!existsSync(file)) throw new Unsupported(`${relative(this.root, file)} does not exist`);
    }
    // A package function listed under `effects` is declared the same way as an assumed one.
    const outside = effects.filter(e => e.call && !PROJECT_FILE.test(e.call.split("::")[0])).map(e => ({ call: e.call, signature: e.narrowed ?? e.signature }));
    this.paths = paths;
    this.narrowed = new Map(effects.filter(e => e.call && e.narrowed).map(e => [e.call, e]));
    // The compiler sees a narrowed project function as the policy says (see narrow.mjs).
    this.rewritten = narrowedSources(this.root, effects);
    const build = options => this.assumedProgram(options, [...assumes, ...outside]);
    this.program = build({ ...OPTIONS, paths });
    this.checker = this.program.getTypeChecker();
    this.lenient = build({ ...OPTIONS, ...LENIENT, paths });
    this.anonymous = new Map(); // key -> shape of an inline object type
    this.types = new Map();      // declaration, or instantiation key -> { lean, text }
    this.dblTypes = new Map();   // same, for shapes whose numbers are `Js.Dbl`
    this.doubles = false;        // set per target: that function's numbers are doubles
    this.shaped = [];            // every type given a Lean shape, with where it was met
    this.typeOwners = new Map(); // Lean name -> the declaration that took it
    this.modeSpecificTypes = new Set(); // Lean names that exist per numeric mode
    this.leanNames = new Set();        // every Lean definition name taken, any kind
    this.packages = new Map();   // package.json path -> { name, version }, for declared types
    this.functions = new Map();  // declaration -> { lean, text } (null while in progress)
    this.constants = new Map();
    this.dblConstants = new Map(); // declaration -> its `Result Js.Dbl` twin's name
    this.fileChecks = new Map();
    this.order = [];
    this.assumes = new Map(assumes.map(a => [a.call, a.signature])); // `module::name` -> its listed signature
    this.assumed = new Map();   // `module::name` -> its Lean name
    this.assumedBy = new Map(); // declaration -> what it relies on, through its calls
    this.current = [];
    this.effects = new Map(effects.filter(e => e.call).map(e => [e.call, e])); // `module::name` -> its policy entry
    this.methodEffects = new Map(effects.filter(e => e.method).map(e => [e.method, e])); // `Class#method` -> its policy entry
    this.serviceEffects = new Map(effects.filter(e => e.service).map(e => [e.service, e])); // `file::Tag` -> its policy entry
    this.serviceTypes = new Map();  // a declared service's interface type -> the tag's class name
    this.serviceEntries = new Map(); // a declared service's tag class name -> its policy entry
    // `decode:`/`encode:` entries: `file::SchemaConst` -> its policy entry, per direction.
    this.schemaEffects = { decode: new Map(effects.filter(e => e.decode).map(e => [e.decode, e])),
      encode: new Map(effects.filter(e => e.encode).map(e => [e.encode, e])) };
    this.otherEffects = effects.filter(e => !e.call && !e.method && !e.service && !e.decode && !e.encode); // `param` entries
    this.usesHandles = false;    // a class or library type was met and is an opaque handle
    this.cutHit = false;         // a recursive type was just cut to a handle
    this.paramHit = false;       // a type parameter was just written into a type
    this.cutFields = new Set();  // the field declarations that hold such a handle in place of their type
    this.declaring = [];         // the types being declared, innermost last: { key, lean, recursive }
    this.effectOps = new Map();  // `module::name` -> { id, lean, args, result }
    this.effectsBy = new Map();  // declaration -> the effect ids it can call, through its calls
    this.argsBy = new Map();     // declaration -> the reads after an `await` that rest on stable arguments
    this.constsBy = new Map();   // declaration -> exported module-level tables it reads after an `await`, which nothing in the program changes
    this.typeTexts = new Set();  // the entries of `order` that declare types
    this.usesWorld = false;      // some async function was translated
    this.strictTypes = false;
    this.taggedErrors = new Map(); // `TaggedError` class declaration -> { lean, tag, ctor, fields }
    this.failures = new Map();     // `_tag` -> the `TaggedError` entry
    this.hazardsOf = null;
    this.promiseWrites = null;         // writes and object aliases across the program files promise callbacks can reach
    this.purryInfo = new Map();    // implementation declaration -> its modelled `purry` dispatch
    this.overloadNames = new Map(); // a declared overload signature -> the Lean name a call to it uses
    this.unmodelledOverloads = new Set(); // same-arity overloads whose types aren't the implementation's
    this.unknownParams = new Set(); // parameters typed `unknown`, which only type tests read
  }

  fail(node, message) {
    const file = node.getSourceFile();
    const { line } = file.getLineAndCharacterOfPosition(node.getStart(file));
    const error = new Unsupported(withHint(`${relative(this.root, file.fileName)}:${line + 1}: ${message}`, { node, checker: this.checker, program: this.program }));
    if (process.env.TRANSLATE_TRACE) console.error(error.stack);
    return error;
  }

  typeState() {
    return {
      order: this.order.length, types: new Map(this.types), dblTypes: new Map(this.dblTypes),
      typeOwners: new Map(this.typeOwners), modeSpecificTypes: new Set(this.modeSpecificTypes),
      leanNames: new Set(this.leanNames), anonymous: new Map(this.anonymous),
      taggedErrors: new Map(this.taggedErrors), failures: new Map(this.failures),
      typeTexts: new Set(this.typeTexts), shaped: [...this.shaped], packages: new Map(this.packages),
      serviceTypes: new Map(this.serviceTypes), serviceEntries: new Map(this.serviceEntries),
      effectOps: new Map(this.effectOps), cutFields: new Set(this.cutFields), declaring: [...this.declaring],
      current: [...this.current], usesHandles: this.usesHandles, usesWorld: this.usesWorld,
      cutHit: this.cutHit, paramHit: this.paramHit,
      nesting: this.nesting && new Map(this.nesting), generic: this.generic && new Map(this.generic),
      wrapped: this.wrapped && new Map(this.wrapped), dictsOpen: this.dictsOpen && new Set(this.dictsOpen),
    };
  }

  restoreTypeState(snapshot) {
    this.order.length = snapshot.order;
    this.types = snapshot.types;
    this.dblTypes = snapshot.dblTypes;
    this.typeOwners = snapshot.typeOwners;
    this.modeSpecificTypes = snapshot.modeSpecificTypes;
    this.leanNames = snapshot.leanNames;
    this.anonymous = snapshot.anonymous;
    this.taggedErrors = snapshot.taggedErrors;
    this.failures = snapshot.failures;
    this.typeTexts = snapshot.typeTexts;
    this.shaped = snapshot.shaped;
    this.packages = snapshot.packages;
    this.serviceTypes = snapshot.serviceTypes;
    this.serviceEntries = snapshot.serviceEntries;
    this.effectOps = snapshot.effectOps;
    this.cutFields = snapshot.cutFields;
    this.declaring = snapshot.declaring;
    this.current = snapshot.current;
    this.usesHandles = snapshot.usesHandles;
    this.usesWorld = snapshot.usesWorld;
    this.cutHit = snapshot.cutHit;
    this.paramHit = snapshot.paramHit;
    this.nesting = snapshot.nesting;
    this.generic = snapshot.generic;
    this.wrapped = snapshot.wrapped;
    this.dictsOpen = snapshot.dictsOpen;
  }

  stubType(type, node) {
    // A protected contract type-checks against every stub, even for refused
    // targets. Only standalone analysis can use an erased signature.
    const snapshot = this.typeState();
    const outer = this.strictTypes;
    this.strictTypes = true;
    try {
      return this.type(type, node);
    } catch (error) {
      if (!(error instanceof Unsupported) || this.contractStubs) throw error;
      this.restoreTypeState(snapshot);
      this.usesHandles = true;
      return "Js.Handle";
    } finally {
      this.strictTypes = outer;
    }
  }

  // `-- src:<file>:<line>` — a Lean comment pinning the emitted lines to the
  // TypeScript they came from. The strength report maps a planted defect's
  // generated-line number back through these markers to name the real code
  // a weak guarantee would also accept. Package files map too: a weak
  // guarantee on a package function points at where it is used from.
  sourceMark(node) {
    // Synthetic nodes (e.g. a `forEach` callback wrapped in a statement) carry
    // no text range; walk up to one that does.
    while (node.pos < 0 && node.parent) node = node.parent;
    if (node.pos < 0) return "";
    const file = node.getSourceFile();
    const { line } = file.getLineAndCharacterOfPosition(node.getStart(file));
    // A path goes into a Lean line comment — a line break in it would end the
    // comment and let a filename inject code into the module.
    const name = relative(this.root, file.fileName).replace(/[\r\n\u2028\u2029]/g, " ");
    return `-- src:${name}:${line + 1}`;
  }

  // ---------------------------------------------------------------- files

  // What the runtime would load must be what is translated, and nothing in
  // the file may change that behind the translation's back.
  checkFile(file) {
    if (!this.fileChecks.has(file)) {
      let problem = null;
      try {
        this.inspectFile(file);
      } catch (error) {
        if (!(error instanceof Unsupported)) throw error;
        problem = error;
      }
      this.fileChecks.set(file, problem);
    }
    // A problem with a file applies to every function in it, not only the first.
    const problem = this.fileChecks.get(file);
    if (problem) throw problem;
  }

  inspectFile(file) {
    const path = realpathSync(file.fileName);
    if (file.isDeclarationFile || !(path === this.repository || path.startsWith(this.repository + sep))) {
      throw new Unsupported(`${file.fileName} is outside the translated package`);
    }
    const stem = path.replace(/\.ts$/, "");
    for (const extension of SHADOW_EXTENSIONS) {
      if (existsSync(stem + extension)) {
        throw new Unsupported(`${relative(this.root, stem + extension)} sits beside the TypeScript source, `
          + "so the program may load it instead");
      }
    }
    if (/@ts-nocheck/.test(file.text)) {
      throw new Unsupported(`${relative(this.root, path)} turns off compiler errors with \`@ts-nocheck\``);
    }
    for (const statement of file.statements) this.checkTopLevel(statement);
  }

  // Only what a function reaches has to be in the subset, so an unrelated import
  // or error elsewhere in the file doesn't matter. This judges one declaration.
  checkDeclaration(declaration) {
    // A comment before `const` belongs to the whole statement.
    const node = ts.isVariableDeclaration(declaration) && ts.isVariableStatement(declaration.parent.parent)
      ? declaration.parent.parent : declaration;
    const file = node.getSourceFile();
    const text = file.text.slice(node.getFullStart(), node.end);
    if (COMPILER_SWITCH.test(text)) throw this.fail(node, "this code turns off compiler errors with a `@ts-` comment");
    const relaxed = this.lenient.getSourceFile(file.fileName);
    const problems = [...this.lenient.getSyntacticDiagnostics(relaxed), ...this.lenient.getSemanticDiagnostics(relaxed)]
      .filter(d => d.start !== undefined && d.start >= node.getFullStart() && d.start < node.end)
      // TS2493 is already a fail-closed tuple bounds error. Let translation reach the
      // element access so it can report the stable tuple-specific refusal instead of a
      // compiler-version-dependent diagnostic.
      .filter(d => d.code !== 2493);
    if (problems.length) {
      const first = problems[0];
      const line = file.getLineAndCharacterOfPosition(first.start).line + 1;
      // effect 3 made `Option`/`Either` yieldable inside `Effect.gen`; effect 4 does not —
      // the compiler rejects it, and the pinned runtime dies with "Not a valid effect".
      const yielded = problems.find(d => /Type '(?:Option|Some|None|Result|Success|Failure)<[^']*>' is not assignable to type 'Effect<any, any, any>'/
        .test(ts.flattenDiagnosticMessageText(d.messageText, " ")));
      if (yielded) {
        const at = file.getLineAndCharacterOfPosition(yielded.start).line + 1;
        throw new Unsupported(`${relative(this.root, realpathSync(file.fileName))}:${at}: \`yield*\` on an \`Option\` or \`Result\` — effect 4 no longer makes them yieldable (a type error, and a defect at run time)`);
      }
      throw new Unsupported(`${relative(this.root, realpathSync(file.fileName))}:${line}: TypeScript error: `
        + ts.flattenDiagnosticMessageText(first.messageText, " "));
    }
  }

  // Module code runs on import. Translated functions assume the built-ins are
  // the real ones, so a file they come from must not replace or extend one.
  checkTopLevel(statement) {
    if (ts.isImportDeclaration(statement) && !statement.importClause) {
      throw this.fail(statement, "an import that exists only for its side effects");
    }
    const walk = node => {
      const target = ts.isBinaryExpression(node) && ts.isAssignmentOperator(node.operatorToken.kind) ? node.left : undefined;
      if (target && this.touchesBuiltin(target)) throw this.fail(node, "this code replaces a built-in, which changes what translated code means");
      if (ts.isCallExpression(node)) {
        const callee = node.expression.getText();
        const first = node.arguments[0];
        if (["Object.defineProperty", "Object.defineProperties", "Object.assign", "Object.setPrototypeOf", "Reflect.set", "Reflect.defineProperty"].includes(callee)
          && first && this.touchesBuiltin(first)) {
          throw this.fail(node, "this code replaces a built-in, which changes what translated code means");
        }
      }
      ts.forEachChild(node, walk);
    };
    walk(statement);
  }

  // `Math.floor`, `Array.prototype.map`, `globalThis.Math` and the like.
  touchesBuiltin(node) {
    let current = unwrap(node);
    if (/\.prototype\b|\bglobalThis\b/.test(current.getText())) return true;
    while (ts.isPropertyAccessExpression(current) || ts.isElementAccessExpression(current)) current = unwrap(current.expression);
    if (!ts.isIdentifier(current)) return false;
    const declaration = this.checker.getSymbolAtLocation(current)?.valueDeclaration;
    return Boolean(declaration) && this.program.isSourceFileDefaultLibrary(declaration.getSourceFile());
  }

  namespace(file) {
    const relativePath = relative(this.root, realpathSync(file.fileName)).replace(/\.ts$/, "");
    return relativePath.split(sep).map(part => part.replace(/[^A-Za-z0-9_]/g, "_").replace(/^(\d)/, "_$1")).map(name).join(".");
  }

  leanName(node, text) {
    return `${this.namespace(node.getSourceFile())}.${name(text)}`;
  }

  // ---------------------------------------------------------------- types

  // Returns a Lean type, as text.
  type(type, node) {
    const { TypeFlags } = ts;
    if (type.flags & TypeFlags.Unknown) {
      throw this.fail(node, "`unknown` is only supported as the type of a function's own parameter, read by `typeof`, `instanceof` and `null`/`undefined` tests");
    }
    if (type.flags & TypeFlags.NumberLike) return this.doubles ? "Js.Dbl" : "Js.Num";
    if (type.flags & TypeFlags.BooleanLike) return "Bool";
    if (type.flags & TypeFlags.BigIntLike) return "Int";
    if (type.flags & (TypeFlags.Void | TypeFlags.Undefined)) return "Unit";
    if (type.flags & TypeFlags.StringLike) return "Js.Str";
    if (bignumberTypeOf(ts, type, this.checker)) { this.bignumberVersion(node); return "Js.Dec"; }
    if (this.checker.isArrayType(type)) return `(List ${this.type(this.checker.getTypeArguments(type)[0], node)})`;
    if (this.checker.isTupleType(type)) return this.tupleType(type, node);
    const collection = this.collection(type);
    if (collection) {
      if (this.checker.isTupleType(collection.args[0])) {
        throw this.fail(node, "tuple keys are not supported because JavaScript compares object keys by identity");
      }
      const [key, value] = collection.args.map(arg => this.type(arg, node));
      const keyed = ["Js.Num", "Js.Str", "Bool", "Int"].includes(key) || this.shape(collection.args[0])?.kind === "enum";
      if (!keyed) throw this.fail(node, "only numbers, strings, booleans and string-literal unions can be keys for now");
      return collection.kind === "Map" ? `(Js.Dict ${key} ${value})` : `(List ${key})`;
    }
    const dict = this.dictRecord(type);
    if (dict) return `(Js.Dict Js.Str ${this.dictValue(type, dict, node, () => this.type(dict, node))})`;
    if ((type.flags & TypeFlags.Object) && !this.checker.isTupleType(type) && !this.checker.getPropertiesOfType(type).length
      && !type.getCallSignatures().length && this.checker.getIndexInfosOfType(type).length) {
      throw this.fail(node, "records with number or symbol keys are not supported");
    }
    if (type.isUnion() && type.types.every(t => t.flags & TypeFlags.NumberLike)) return this.doubles ? "Js.Dbl" : "Js.Num";
    if (type.isUnion() && type.types.every(t => t.flags & TypeFlags.BigIntLike)) return "Int";
    if (this.bound(type)) return this.type(this.bound(type), node);
    if (type.flags & TypeFlags.TypeParameter) {
      this.paramHit = true;
      return name(type.symbol.name);
    }
    // `NonNullable<T>` is `T & {}`. A `T` that can't hold `null` or `undefined` never gets here.
    if (type.flags & TypeFlags.Intersection && type.types.some(t => t.flags & TypeFlags.TypeParameter)) {
      throw this.fail(node, this.nullableParameter(type.types.find(t => t.flags & TypeFlags.TypeParameter)));
    }
    {
      const sym = type.aliasSymbol ?? type.symbol;
      const decl = sym?.declarations?.find(d => taggedErrorOf(ts, d));
      if (decl) return `_root_.${this.declareTaggedError(decl, type, node)}`;
    }
    // The `effect` package's `Option<A>` is the model's `Option A` — the same Lean type a
    // `A | undefined` becomes; only the Node values differ (`Option.some`/`none` objects).
    {
      const inner = effectOptionOf(ts, this.checker, type);
      if (inner) {
        if (inner.flags & TypeFlags.Never) throw this.fail(node, "an `Option<never>` has no value type — write the `Option`'s type out");
        if ((inner.isUnion() && this.nullish(inner)) || inner.flags & (TypeFlags.Null | TypeFlags.Undefined | TypeFlags.Void)) throw this.fail(node, "an `Option` of a value that can itself be `null` or `undefined` is not supported — the model's `Option` has one empty case");
        return `(Option ${this.type(inner, node)})`;
      }
    }
    if (type.flags & TypeFlags.Object && this.handlesAllowed() && this.handleOf(type)) {
      this.usesHandles = true;
      return "Js.Handle";
    }
    if (type.isUnion()) {
      const parts = type.types.filter(t => !(t.flags & (TypeFlags.Null | TypeFlags.Undefined)));
      if (parts.length < type.types.length) {
        const loose = parts.find(t => t.flags & TypeFlags.TypeParameter && !this.bound(t) && !this.nonNullish(t));
        if (loose) throw this.fail(node, this.nullableParameter(loose));
        const rest = parts.length === 1 ? parts[0] : this.checker.getNonNullableType(type);
        return `(Option ${this.type(rest, node)})`;
      }
      if (!type.aliasSymbol && parts.every(t => t.flags & TypeFlags.StringLike)) return "Js.Str";
    }
    const symbol = type.aliasSymbol ?? type.symbol;
    const declaration = symbol?.declarations?.[0];
    const library = declaration && this.program.isSourceFileDefaultLibrary(declaration.getSourceFile());
    if (declaration && !library && (ts.isInterfaceDeclaration(declaration) || ts.isTypeAliasDeclaration(declaration))) {
      const lean = this.declareType(declaration, type, node);
      if (lean === "Js.Handle") return lean;
      const { args } = this.instantiation(declaration, type, node);
      return args ? `(_root_.${lean} ${args.join(" ")})` : `_root_.${lean}`;
    }
    if (type.flags & TypeFlags.Object && (symbol?.name === "__type" || symbol?.name === "__object")) {
      return `_root_.${this.declareAnonymous(type, node).lean}`;
    }
    if (type.isUnion?.()) { const u = this.effectUnionOf(type, node); if (u) return this.type(u.a, node); }
    throw this.fail(node, `the type \`${this.checker.typeToString(type)}\` is not supported yet`);
  }

  // An inline object type becomes a structure named after its shape, so that the
  // same shape written twice is one Lean type.
  declareAnonymous(type, node) {
    const outer = this.paramHit;
    this.paramHit = false;
    this.declaring.push({ key: null });
    let fields;
    try {
      fields = this.fields(type, node).map(f => ({ ...f, lean: this.fieldType(f) }));
    } finally {
      this.declaring.pop();
    }
    if (this.paramHit) throw this.fail(node, "an inline object type over a type parameter is not supported yet; declare it as a generic `interface`");
    this.paramHit = outer;
    // A record with no named fields carries no information, so its Lean type has one value. That is only
    // sound where nothing can read a member it hides (`property` refuses those), and in async code.
    if (!fields.length && !this.handlesAllowed()) throw this.fail(node, "empty records are not supported");
    const key = fields.map(f => `${f.name}:${f.lean}`).sort().join(",");
    if (!this.anonymous.has(key)) {
      const hash = createHash("sha256").update(key).digest("hex").slice(0, 10);
      const lean = `Proofci.Inline.R${hash}`;
      const lines = fields.map(f => `  ${name(f.name)} : ${f.lean}`);
      const text = [`structure ${lean} where`, ...lines, "deriving DecidableEq, Repr"].join("\n");
      this.anonymous.set(key, { lean, kind: "record", fields: fields.map(f => f.name) });
      this.typeTexts.add(text);
      this.order.push(text);
      this.shaped.push({ type, node });
    }
    return this.anonymous.get(key);
  }

  fieldType(field) {
    const lean = this.type(field.type, field.node);
    return (field.optional ?? field.node.questionToken) && !lean.startsWith("(Option ") ? `(Option ${lean})` : lean;
  }

  // The package a declaration file ships in, by the nearest manifest with a name.
  packageOf(file) {
    const path = realpathSync(file.fileName);
    if (!(path === this.repository || path.startsWith(this.repository + sep))) {
      throw new Unsupported(`${file.fileName} is outside the translated package`);
    }
    for (let dir = dirname(path); dir.startsWith(this.repository); dir = dirname(dir)) {
      const manifest = join(dir, "package.json");
      if (!existsSync(manifest)) continue;
      if (!this.packages.has(manifest)) {
        const { name: package_, version } = JSON.parse(readFileSync(manifest, "utf8"));
        this.packages.set(manifest, package_ ? { name: package_, version, dir } : null);
      }
      if (this.packages.get(manifest)) return this.packages.get(manifest);
    }
    return undefined;
  }

  // A type in a declaration file has no code of its own, so what a file check
  // looks for can't be there. Its fields are a claim about values, as they are
  // for any declared type. The name leaves out the version and the install
  // layout, so a guarantee about the type survives a package update or a
  // different package manager, as long as the type keeps its shape.
  leanTypeName(declaration) {
    const file = declaration.getSourceFile();
    const found = file.isDeclarationFile ? this.packageOf(file) : undefined;
    if (!found) return this.leanName(declaration, declaration.name.text);
    const inside = relative(found.dir, realpathSync(file.fileName)).replace(/\.d\.[cm]?ts$/, "");
    const parts = [...found.name.split("/"), ...inside.split(sep)]
      .map(part => part.replace(/[^A-Za-z0-9_]/g, "_").replace(/^(\d)/, "_$1")).map(name);
    return `Proofci.Package.${parts.join(".")}.${name(declaration.name.text)}`;
  }

  // `T extends { to: string }` is read at its bound, so its fields can be read. The bridge
  // still checks the body, and a caller passing a wider type simply won't elaborate.
  bound(type) {
    if (!(type.flags & ts.TypeFlags.TypeParameter)) return undefined;
    const bound = this.checker.getBaseConstraintOfType(type);
    if (!bound || bound === type || !(bound.flags & ts.TypeFlags.Object) || this.checker.isArrayType(bound)) return undefined;
    if (bound.getCallSignatures().length || !this.checker.getPropertiesOfType(bound).length) return undefined;
    return bound;
  }

  // A `T` written next to `null` or `undefined` is only the same in Lean when `T` can't hold them
  // itself: `Option T` at `T = number | undefined` has two values for one `undefined`.
  mayBeObject(type) {
    if (type.isUnion()) return type.types.some(t => this.mayBeObject(t));
    if (!(type.flags & ts.TypeFlags.TypeParameter)) return Boolean(type.flags & ts.TypeFlags.Object);
    const bound = this.checker.getBaseConstraintOfType(type);
    const primitive = ts.TypeFlags.NumberLike | ts.TypeFlags.StringLike | ts.TypeFlags.BooleanLike | ts.TypeFlags.BigIntLike;
    return !bound || bound === type || !(bound.isUnion() ? bound.types : [bound]).every(t => t.flags & primitive);
  }

  nonNullish(type) {
    return this.checker.getNonNullableType(type) === type;
  }

  nullableParameter(type) {
    const text = type.symbol.name;
    return `\`${text}\` could itself be \`null\` or \`undefined\`, which a union with them would hide; write \`${text} extends {}\` to rule that out`;
  }

  // The Lean type of `type`, and whether it mentions a type parameter.
  typeWithParams(type, node) {
    const outer = this.paramHit;
    this.paramHit = false;
    try {
      const lean = this.type(type, node);
      return { lean, params: this.paramHit };
    } finally {
      this.paramHit ||= outer;
    }
  }

  generics(fn) {
    return (fn.typeParameters ?? [])
      .filter(t => !this.bound(this.checker.getTypeAtLocation(t)))
      .map(t => `{${name(t.name.text)} : Type} [DecidableEq ${name(t.name.text)}]`);
  }

  // Each use of a generic type with known arguments is its own Lean type, so `Page<string>` and
  // `Page<number>` are separate structures. A use over a type parameter (`Page<T>`) is one structure
  // with Lean parameters, written from the declaration and applied to the arguments.
  typeArguments(type) {
    const declaration = (type.aliasSymbol ?? type.symbol).declarations[0];
    const argumentTypes = type.aliasTypeArguments ?? (type.objectFlags & ts.ObjectFlags.Reference ? this.checker.getTypeArguments(type) : []);
    return argumentTypes.slice(0, declaration.typeParameters.length);
  }

  instantiation(declaration, type, node) {
    if (!declaration.typeParameters?.length) return { key: declaration, suffix: "" };
    const given = this.typeArguments(type);
    if (given.length !== declaration.typeParameters.length) throw this.fail(node, "this use of a generic type has no arguments to read");
    if (given.some(arg => arg.flags & ts.TypeFlags.TypeParameter && this.bound(arg))) throw this.fail(node, "a generic type over a type parameter with a bound is not supported yet");
    const args = given.map(arg => this.typeWithParams(arg, node));
    const wrapped = this.wrappedParams(declaration);
    // The declaration's own parameters, met inside it, are not an argument.
    const own = declaration.typeParameters.map(t => this.checker.getTypeAtLocation(t));
    const nested = given.some((arg, i) => wrapped.has(i) && arg !== own[i] && !this.nonNullish(arg));
    const generic = { key: `${this.leanTypeName(declaration)}<>`, suffix: "", args: args.map(arg => arg.lean), params: declaration.typeParameters.map(t => name(t.name.text)) };
    if (args.some(arg => arg.params)) {
      if (own.some(t => this.bound(t))) throw this.fail(node, "a generic type over a type parameter is not supported yet when its own parameters have a bound");
      if (nested) throw this.fail(node, "a type argument that may be `null` or `undefined` would be wrapped twice here, as the generic type already lets that parameter be missing");
      return generic;
    }
    // A shared structure would wrap such an argument twice; a copy for this use has the flat type.
    if (!nested && this.parameterized(declaration)) return generic;
    const text = args.map(arg => arg.lean).join(",");
    const hash = createHash("sha256").update(text).digest("hex").slice(0, 10);
    return { key: `${this.leanTypeName(declaration)}<${text}>`, suffix: `_${hash}` };
  }

  // The parameters a generic declaration puts in a union with `null` or `undefined` (an optional
  // field is one), by index.
  wrappedParams(declaration) {
    this.wrapped ??= new Map();
    if (this.wrapped.has(declaration)) return this.wrapped.get(declaration);
    const params = declaration.typeParameters.map(t => this.checker.getTypeAtLocation(t));
    const found = new Set();
    this.wrapped.set(declaration, found);
    const seen = [new Set(), new Set()];
    const walk = (type, missing) => {
      if (seen[+missing].has(type)) return;
      seen[+missing].add(type);
      const i = params.indexOf(type);
      if (i >= 0) { if (missing) found.add(i); return; }
      if (type.isUnion()) {
        const m = missing || type.types.some(t => t.flags & (ts.TypeFlags.Null | ts.TypeFlags.Undefined));
        type.types.forEach(t => walk(t, m));
        return;
      }
      const args = type.aliasTypeArguments ?? (type.objectFlags & ts.ObjectFlags.Reference ? this.checker.getTypeArguments(type) : []);
      args.forEach(t => walk(t, false));
    };
    const self = this.checker.getDeclaredTypeOfSymbol(this.checker.getSymbolAtLocation(declaration.name));
    for (const member of self.isUnion() ? self.types : [self]) {
      for (const p of this.checker.getPropertiesOfType(member)) walk(this.checker.getTypeOfSymbol(p), !!(p.flags & ts.SymbolFlags.Optional));
    }
    return found;
  }

  // Whether a generic declaration is one Lean structure with parameters, which every use shares.
  // One whose fields can't be written over a free parameter is copied per use instead.
  parameterized(declaration) {
    this.generic ??= new Map();
    if (this.generic.has(declaration)) return this.generic.get(declaration);
    const own = declaration.typeParameters.map(t => this.checker.getTypeAtLocation(t));
    if (own.some(t => this.bound(t))) return false;
    this.generic.set(declaration, true);
    const self = this.checker.getDeclaredTypeOfSymbol(this.checker.getSymbolAtLocation(declaration.name));
    // The declaration's own parameters are not a use of a type parameter where it is used.
    const outer = this.paramHit;
    try {
      this.declareType(declaration, self, declaration);
    } catch (error) {
      if (!(error instanceof Unsupported)) throw error;
      this.generic.set(declaration, false);
      this.typeTable().delete(`${this.leanTypeName(declaration)}<>`);
      this.typeOwners.delete(this.leanTypeName(declaration));
    } finally {
      this.paramHit = outer;
    }
    return this.generic.get(declaration);
  }

  // Declared shapes are kept apart by whether their `number` fields are doubles,
  // so a record can be used by integer-only and fractional code alike.
  typeTable() { return this.doubles ? this.dblTypes : this.types; }

  declareType(declaration, type, node = declaration) {
    const { key, suffix, params } = this.instantiation(declaration, type, node);
    // A type that never mentions `number` translates identically in both
    // modes — mirror the other table's declaration instead of duplicating it.
    if (!this.typeTable().has(key)) {
      const cross = this.doubles ? this.types : this.dblTypes;
      if (cross.has(key) && !this.mentionsNumber(type, declaration)) this.typeTable().set(key, cross.get(key));
    }
    if (this.typeTable().has(key)) {
      const known = this.typeTable().get(key);
      if (!known) {
        // A type that contains itself is cut where it recurs: the inner value is an opaque handle, which a
        // function can pass around and compare with `null` but not look into. A function that reads only
        // as deep as the first level therefore means the same in the model as in JavaScript.
        // One that holds itself directly is an inductive type in async code too, so its shape doesn't
        // depend on which function declared it first.
        const inner = this.declaring.at(-1);
        if (inner?.key === key) {
          inner.recursive = true;
          return inner.lean;
        }
        // Declared types that hold each other are one `mutual` block of inductive types.
        const at = this.declaring.findIndex(d => d.key === key);
        if (at >= 0 && this.declaring.slice(at).every(d => d.key !== null)) return this.closeTypeCycle(at);
        if (this.handlesAllowed()) {
          this.usesHandles = true;
          this.cutHit = true;
          return "Js.Handle";
        }
        throw this.fail(declaration, "a type that recurs through an inline object type is not supported yet");
      }
      // A finished member of a block still open is part of a cycle through the stack too.
      if (known.group && this.declaring.includes(known.group.root)) {
        const at = this.declaring.indexOf(known.group.root);
        if (this.declaring.slice(at).every(d => d.key !== null)) this.closeTypeCycle(at);
        else if (this.handlesAllowed()) {
          this.usesHandles = true;
          this.cutHit = true;
          return "Js.Handle";
        } else throw this.fail(declaration, "a type that recurs through an inline object type is not supported yet");
      }
      return known.lean;
    }
    const file = declaration.getSourceFile();
    if (file.isDeclarationFile) this.packageOf(file);
    else {
      this.checkFile(file);
      this.checkDeclaration(declaration);
    }
    let lean = `${this.leanTypeName(declaration)}${suffix}`;
    // The other numeric mode can already own the plain name for this
    // declaration — but only a type mentioning `number` differs between modes,
    // so a bigint- or string-only record is declared once and shared.
    if (this.typeOwners.get(lean) === declaration && this.mentionsNumber(type, declaration)) {
      this.modeSpecificTypes.add(lean);
      lean += this.doubles ? "Dbl" : "Num";
      this.modeSpecificTypes.add(lean);
    }
    // Two installed versions of a package can both declare a type at this name.
    if ((this.typeOwners.get(lean) ?? declaration) !== declaration) {
      throw this.fail(declaration, `two declarations of \`${declaration.name.text}\` would share a Lean name`);
    }
    this.typeOwners.set(lean, declaration);
    this.leanNames.add(lean);
    this.typeTable().set(key, null);
    this.nesting ??= new Map();
    const depth = this.nesting.get(declaration) ?? 0;
    if (depth > 8) throw this.fail(declaration, "a generic type that contains itself at a growing type argument is not supported");
    this.nesting.set(declaration, depth + 1);
    let shape;
    const outerCut = this.cutHit;
    this.cutHit = false;
    const own = params ? this.checker.getDeclaredTypeOfSymbol(this.checker.getSymbolAtLocation(declaration.name)) : type;
    const entry = { key, lean, recursive: false };
    this.declaring.push(entry);
    try {
      if (own.isUnion()) {
        shape = this.declareUnion(declaration, own, lean);
        if (this.cutHit) throw this.fail(declaration, "recursive types are not supported yet in a union");
      } else shape = this.declareRecord(declaration, own, lean);
    } finally {
      this.declaring.pop();
      this.nesting.set(declaration, depth);
    }
    // A generic type that holds itself is copied per use instead (see `parameterized`).
    if (entry.recursive && params) throw this.fail(declaration, "a generic type that holds itself is not supported yet over a type parameter");
    if (entry.group) {
      const group = entry.group;
      group.done.push({ lean, shape });
      this.cutHit = outerCut;
      if (group.root !== entry) {
        this.typeTable().set(key, { lean, ...shape, recursive: true, group });
        this.shaped.push({ type, node });
        return lean;
      }
      shape = { ...shape, recursive: true, text: recursiveEquality(group.done, (_, message) => this.fail(declaration, message)) };
      for (const [k, v] of this.typeTable()) if (v?.group === group) this.typeTable().set(k, { ...v, group: undefined });
    } else if (entry.recursive) shape = { ...shape, recursive: true, text: recursiveEquality([{ lean, shape }], (_, message) => this.fail(declaration, message)) };
    this.cutHit = outerCut;
    if (params) {
      if (shape.kind === "enum") throw this.fail(declaration, "this generic type is not supported yet");
      const header = shape.text.indexOf(" where");
      shape = { ...shape, params, own, text: `${shape.text.slice(0, header)} ${params.map(p => `(${p} : Type)`).join(" ")}${shape.text.slice(header)}` };
    }
    this.typeTable().set(key, { lean, ...shape });
    this.shaped.push({ type, node });
    this.typeTexts.add(shape.text);
    this.order.push(shape.text);
    return lean;
  }

  // The declared types on the stack from `at` up hold each other: they become one group, emitted
  // as a `mutual` block when its first member is done.
  closeTypeCycle(at) {
    const members = this.declaring.slice(at);
    const groups = new Set(members.map(d => d.group).filter(Boolean));
    const group = { root: members[0], done: [] };
    for (const g of groups) {
      group.done.push(...g.done);
      if (this.declaring.indexOf(g.root) < this.declaring.indexOf(group.root)) group.root = g.root;
    }
    for (const d of this.declaring) if (members.includes(d) || groups.has(d.group)) Object.assign(d, { group, recursive: true });
    for (const [k, v] of this.typeTable()) if (v && groups.has(v.group)) this.typeTable().set(k, { ...v, group });
    return members[0].lean;
  }

  fields(type, declaration) {
    // `[key: string]: T` allows other members next to the named ones. They are left out of the
    // record, so a read through the signature is refused where it happens (`property`), as is a
    // spread, which would copy them. A function that reads only the named fields can't tell.
    return this.checker.getPropertiesOfType(type).map(property => {
      const node = property.valueDeclaration;
      if (!node) {
        // Mapped/conditional records (like `Effect.all`'s `{ k: A }` result) have
        // members with no declaration; methods and accessors still do.
        if (property.flags & (ts.SymbolFlags.Method | ts.SymbolFlags.GetAccessor | ts.SymbolFlags.SetAccessor)) {
          throw this.fail(declaration, `\`${property.name}\` is not a plain field`);
        }
        return { name: property.name, type: this.checker.getTypeOfSymbolAtLocation(property, declaration), node: declaration,
          optional: Boolean(property.flags & ts.SymbolFlags.Optional) };
      }
      if (!(ts.isPropertySignature(node) || ts.isPropertyAssignment(node) || ts.isShorthandPropertyAssignment(node))) {
        throw this.fail(declaration, `\`${property.name}\` is not a plain field`);
      }
      return { name: property.name, type: this.checker.getTypeOfSymbolAtLocation(property, node), node };
    });
  }

  declareRecord(declaration, type, lean) {
    if (!(type.flags & ts.TypeFlags.Object)) throw this.fail(declaration, "this type is not supported yet");
    const fields = this.fields(type, declaration);
    if (!fields.length && !this.handlesAllowed()) throw this.fail(declaration, "empty records are not supported");
    const cuts = [];
    const lines = fields.map(f => {
      const outer = this.cutHit;
      this.cutHit = false;
      const lean = this.fieldType(f);
      if (this.cutHit) { this.cutFields.add(f.node); cuts.push(f.name); }
      this.cutHit = outer;
      return `  ${name(f.name)} : ${lean}`;
    });
    return { kind: "record", fields: fields.map(f => f.name), cuts,
      ctors: [{ name: "mk", types: lines.map(l => l.slice(l.indexOf(" : ") + 3)) }],
      text: [`structure ${lean} where`, ...lines, "deriving DecidableEq, Repr"].join("\n") };
  }

  // A union of string literals is an enumeration. A union of records tagged by
  // a shared `kind` field is an inductive type with one constructor each.
  declareUnion(declaration, type, lean) {
    if (type.types.every(t => t.isStringLiteral())) {
      const tags = type.types.map(t => t.value);
      return { kind: "enum", tags,
        text: [`inductive ${lean} where`, ...tags.map(t => `  | ${ctor(t)}`), "deriving DecidableEq, Repr", "",
          `def ${lean}.toJsStr : ${lean} → Js.Str`, ...tags.map(t => `  | .${ctor(t)} => ${leanString(t)}`)].join("\n") };
    }
    const variants = type.types.map(member => {
      if (!(member.flags & ts.TypeFlags.Object)) throw this.fail(declaration, "unions must be tagged records");
      const fields = this.fields(member, declaration);
      const tag = fields.find(f => f.name === "kind");
      if (!tag || !tag.type.isStringLiteral()) throw this.fail(declaration, "union members need a string `kind` field");
      return { tag: tag.type.value, fields: fields.filter(f => f.name !== "kind") };
    });
    const ctors = variants.map(v => ({ name: ctor(v.tag), types: v.fields.map(f => this.fieldType(f)) }));
    const lines = variants.map((v, i) => `  | ${name(v.tag)} ${v.fields.map((f, j) => `(${name(f.name)} : ${ctors[i].types[j]})`).join(" ")}`);
    return { kind: "tagged", variants: variants.map(v => ({ tag: v.tag, fields: v.fields.map(f => f.name) })), ctors,
      text: [`inductive ${lean} where`, ...lines, "deriving DecidableEq, Repr"].join("\n") };
  }

  // `Map<K, V>` or `Set<K>`, from the standard library rather than a lookalike.
  collection(type) {
    const name_ = type.symbol?.name;
    if (name_ !== "Map" && name_ !== "Set" && name_ !== "ReadonlyMap" && name_ !== "ReadonlySet") return undefined;
    const declaration = type.symbol.declarations?.[0];
    if (!declaration || !this.program.isSourceFileDefaultLibrary(declaration.getSourceFile())) return undefined;
    return { kind: name_.replace("Readonly", ""), args: this.checker.getTypeArguments(type) };
  }

  // The element types of a fixed-length tuple. Optional, rest and variadic
  // elements make the runtime length or presence of slots data-dependent, so
  // they stay outside the product representation.
  fixedTuple(type, node) {
    if (!this.checker.isTupleType(type)) return undefined;
    const target = type.target ?? {};
    const flags = target.elementFlags ?? [];
    if (target.hasRestElement || flags.some(flag => flag & (ts.ElementFlags.Rest | ts.ElementFlags.Variadic))) {
      throw this.fail(node, "rest and variadic tuple elements are not supported");
    }
    if (flags.some(flag => flag & ts.ElementFlags.Optional)) {
      throw this.fail(node, "optional tuple elements are not supported");
    }
    const elements = this.checker.getTypeArguments(type).slice(0, target.fixedLength ?? flags.length);
    if (elements.length !== flags.length || flags.some(flag => flag !== ts.ElementFlags.Required)) {
      throw this.fail(node, "this tuple shape is not supported yet");
    }
    return elements;
  }

  // A fixed tuple is a right-nested Lean product. The degenerate cases erase
  // their wrapper: `readonly []` carries no data (`Unit`), and a 1-tuple is its
  // element. Tuple length and indexing are static, so the erasure is invisible.
  tupleType(type, node) {
    const elements = this.fixedTuple(type, node).map(element => this.type(element, node));
    if (!elements.length) return "Unit";
    if (elements.length === 1) return elements[0];
    return `(${elements.join(" × ")})`;
  }

  // `Record<string, V>` or `{ [k: string]: V }` with no other members: the value type `V`.
  dictRecord(type) {
    if (!type || !(type.flags & ts.TypeFlags.Object) || this.checker.isArrayType(type) || this.checker.isTupleType(type) || this.collection(type)) return undefined;
    if (this.checker.getPropertiesOfType(type).length || type.getCallSignatures().length || type.getConstructSignatures().length) return undefined;
    return this.checker.getIndexInfoOfType(type, ts.IndexKind.String)?.type;
  }

  // `r[k]` reads `undefined` for a missing key, so a value that may be nullish couldn't be told apart.
  dictValue(type, value, node, inner) {
    if ((value.isUnion() && this.nullish(value)) || value.flags & (ts.TypeFlags.Null | ts.TypeFlags.Undefined)) throw this.fail(node, "a record of dynamic keys whose values may be `null` or `undefined` is not supported");
    this.dictsOpen ??= new Set();
    if (this.dictsOpen.has(type)) throw this.fail(node, "a record of dynamic keys that holds itself is not supported");
    this.dictsOpen.add(type);
    try { return inner(); } finally { this.dictsOpen.delete(type); }
  }

  // A description of a type, for generating and reading values of it.
  // Handles belong to async code, which has no bridge to Core to carry them through.
  handlesAllowed() {
    if (this.strictTypes) return false;
    return !this.current.length || this.current.some(d => this.isAsync(this.bodyOf(d)) || this.functions.get(d)?.effect);
  }

  // A value of a class, or of a type with methods (a service or a library object), is an opaque handle:
  // a function may pass it around, compare it with `null` and use it as the receiver of a call listed
  // under `effects`, and nothing else. The class name when it is one, otherwise nothing.
  handleOf(type) {
    const svc = this.serviceTypes.size ? this.serviceOf(type) : undefined;
    if (svc) return svc;
    const symbol = type.symbol;
    if (symbol?.name === "__type" || symbol?.name === "__object") return undefined; // written inline: a record
    if (!symbol || !(type.flags & ts.TypeFlags.Object) || this.checker.isArrayType(type) || this.checker.isTupleType(type) || this.collection(type) || this.dictRecord(type)) return undefined;
    if (type.getCallSignatures().length || type.getConstructSignatures().length) return undefined; // a function, not an object
    if (["Promise", "PromiseLike", "ReadonlyArray", "ArrayLike", "Iterable", "IterableIterator", "Generator", "AsyncGenerator", "Function", "Symbol"].includes(symbol.name)) return undefined;
    // A `TaggedError` class is a declared record, not an opaque handle.
    if (symbol?.declarations?.some(d => taggedErrorOf(ts, d))) return undefined;
    const isClass = Boolean(symbol.flags & ts.SymbolFlags.Class);
    const hasMethods = this.checker.getPropertiesOfType(type).some(property => {
      const declaration = property.valueDeclaration ?? property.declarations?.[0];
      return declaration && this.checker.getTypeOfSymbolAtLocation(property, declaration).getCallSignatures().length > 0;
    });
    return isClass || hasMethods ? (type.aliasSymbol?.name ?? symbol.name) : undefined;
  }

  // The tag name a service's interface type maps to, once a `yield*`/`Effect.service` on its
  // tag registered it (`serviceTagEntry`), or undefined. Service handles keep their tag's name
  // so `method: Tag#m` entries and the Node stand-in's `__class` agree.
  serviceOf(type) {
    const inner = this.checker.getNonNullableType(type);
    for (const [svcType, name] of this.serviceTypes) {
      if (inner === svcType || (inner.symbol && inner.symbol === svcType.symbol)) return name;
    }
    return undefined;
  }

  // A `Context.Service`/`Context.Tag` named in code (`Tag`, `Ns.Tag`, the argument of
  // `Effect.service`): { entry, tag } for a tag the policy declares under `effects`,
  // { undeclared } for a tag it doesn't, or undefined when `node` isn't a service tag.
  serviceTagEntry(node) {
    const tag = serviceTagOf(ts, this.checker, node);
    if (!tag) return undefined;
    const file = relative(this.root, realpathSync(tag.declaration.getSourceFile().fileName)).split(sep).join("/");
    const entry = this.serviceEffects.get(`${file}::${tag.name}`);
    if (!entry) return { undeclared: tag, key: `${file}::${tag.name}` };
    const svcType = serviceTypeOf(ts, this.checker, tag.declaration);
    if (svcType) this.serviceTypes.set(svcType, tag.name);
    this.serviceEntries.set(tag.name, entry);
    return { entry, tag };
  }

  describe(type, node) {
    if (type.flags & ts.TypeFlags.Unknown && ts.isParameter(node)) return { kind: "unknown" };
    const lean = this.type(type, node);
    // A tuple is a source-level array even when its Lean product erases a
    // degenerate wrapper (`Unit` for `[]`, the element for `[A]`). Input
    // generation must receive that source shape; `term` performs the erasure.
    if (this.checker.isTupleType(type)) {
      return { kind: "tuple", elements: this.fixedTuple(type, node).map(element => this.describe(element, node)) };
    }
    if (lean === "Js.Handle") return { kind: "handle", name: this.handleOf(type) ?? type.symbol?.name ?? "object" };
    {
      const inner = effectOptionOf(ts, this.checker, type);
      // Generated, shrunk and written to Lean exactly as a `T | undefined`; the Node
      // comparison materializes `Option.some`/`Option.none()` where `effectOption` is set.
      if (inner) return { kind: "optional", nothing: "undefined", effectOption: true, inner: this.describe(inner, node) };
    }
    if (lean === "Js.Num") return { kind: "number" };
    if (lean === "Js.Dbl") return { kind: "double" };
    if (lean === "Bool") return { kind: "boolean" };
    if (lean === "Int") return { kind: "bigint" };
    if (lean === "Unit") return { kind: "void" };
    if (lean === "Js.Str") return { kind: "string" };
    if (lean === "Js.Dec") return { kind: "decimal" };
    if (this.checker.isArrayType(type)) return { kind: "array", item: this.describe(this.checker.getTypeArguments(type)[0], node) };
    if (this.bound(type)) return this.describe(this.bound(type), node);
    if (type.flags & ts.TypeFlags.TypeParameter) {
      const bound = this.checker.getBaseConstraintOfType(type);
      return { kind: "generic", name: type.symbol.name, lean: name(type.symbol.name), nonNull: this.nonNullish(type),
        numbers: !bound || this.checker.isTypeAssignableTo(this.checker.getNumberType(), bound) };
    }
    if (type.isUnion() && this.nullish(type)) {
      const nothing = type.types.some(t => t.flags & ts.TypeFlags.Null) ? "null" : "undefined";
      return { kind: "optional", nothing, both: type.types.filter(t => t.flags & (ts.TypeFlags.Null | ts.TypeFlags.Undefined)).length > 1, inner: this.describe(this.checker.getNonNullableType(type), node) };
    }
    const collection = this.collection(type);
    if (collection?.kind === "Map") return { kind: "map", key: this.describe(collection.args[0], node), value: this.describe(collection.args[1], node) };
    if (collection) return { kind: "set", item: this.describe(collection.args[0], node) };
    const dict = this.dictRecord(type);
    if (dict) return { kind: "dict", value: this.dictValue(type, dict, node, () => this.describe(dict, node)) };
    const shape = this.shape(type);
    const fields = owner => this.fields(owner, node).map(f => {
      const described = this.describe(f.type, f.node);
      const omittable = Boolean(f.optional ?? f.node.questionToken);
      const optional = omittable && described.kind !== "optional";
      return { name: f.name, lean: name(f.name), ...(omittable ? { omittable: true } : {}),
        type: optional ? { kind: "optional", nothing: "undefined", inner: described, presentUndefined: false } : described };
    });
    if (shape.kind === "enum") return { kind: "enum", lean: shape.lean, tags: shape.tags.map(t => ({ tag: t, lean: ctor(t) })) };
    // A type met again inside itself is a reference to the enclosing description, or was cut to a handle
    // there in async code (see `declareType`) and is described as one.
    this.describing ??= new Set();
    const args = shape.params && this.typeArguments(type).map(t => this.describe(t, node));
    if (this.describing.has(shape.lean)) return shape.recursive ? { kind: "recursive", lean: shape.lean } : { kind: "handle", name: type.symbol?.name ?? "object" };
    this.describing.add(shape.lean);
    try {
      if (!shape.params) return shape.kind === "record" ? { kind: "record", lean: shape.lean, fields: fields(type) } : this.describeTagged(type, shape, fields, node);
      const by = new Map(shape.params.map((p, i) => [p, args[i]]));
      if (shape.kind === "tagged") {
        if (!shape.own?.isUnion()) throw this.fail(node, "a generic union over a type parameter has no description yet");
        const declared = this.describeTagged(shape.own, shape, fields, node).variants;
        return { kind: "tagged", lean: shape.lean, variants: declared.map(v => ({ ...v, fields: substitute(v.fields, by) })), params: shape.params, args: args.map(skeleton), declared };
      }
      if (shape.kind !== "record") throw this.fail(node, "a generic union over a type parameter has no description yet");
      // A use is its declaration with the arguments put in, so it is cut where the declaration is.
      const declared = fields(shape.own);
      return { kind: "record", lean: shape.lean, fields: substitute(declared, by), params: shape.params, args: args.map(skeleton), declared };
    } finally {
      this.describing.delete(shape.lean);
    }
  }

  describeTagged(type, shape, fields, node) {
    return { kind: "tagged", lean: shape.lean, variants: type.types.map(member => {
      const all = fields(member);
      const tag = all.find(f => f.name === "kind");
      const literal = this.fields(member, node).find(f => f.name === "kind").type.value;
      return { tag: literal, lean: name(literal), fields: all.filter(f => f !== tag) };
    }) };
  }

  // ---------------------------------------------------------- Effect (phase 1)

  // `Effect.<member>` of a call's callee, or `undefined`.
  effectMember(callee) { return effectMember(ts, this.checker, callee); }

  // The `effect` package's `Effect<A, E, never>`, or `undefined`. `R ≠ never` (services) refuses.
  effectOf(type, node) {
    if (effectTypeOf(type)) {
      this.effectVersion(node);
      const [a, e, r] = this.checker.getTypeArguments(type);
      if (r && !(r.flags & ts.TypeFlags.Never) && !serviceTagOfType(ts, r)) {
        throw this.fail(node, "an `Effect`'s `R` may only ask for `Context.Service`/`Context.Tag` services — this `R` asks for something else");
      }
      return { a, e };
    }
    // `function*`'s return type is `Generator<Yielded, Returned, Next>`: the
    // `Effect` the generator makes is the `Returned` argument, its failures the
    // union of the yielded effects'.
    const symbol = type?.symbol ?? type?.aliasSymbol;
    if (!["Generator", "IterableIterator", "IteratorObject"].includes(symbol?.name)) {
      return this.effectUnionOf(type, node);
    }
    const args = this.checker.getTypeArguments(type);
    const yielded = args[0] && this.effectOf(args[0], node);
    if (!yielded) return undefined;
    return { a: args[1] ?? yielded.a, e: yielded.e };
  }

  // The model is written against `effect` 4.1.x: a project resolving a different
  // major.minor would check one version's semantics against another's, so it refuses.
  effectVersion(node) {
    if (this.effectChecked) return;
    // Only the project's own `node_modules/effect` counts: a dependency may vendor its
    // own nested copy the target never resolves. The shallowest match is that copy.
    const dirs = [];
    for (const f of this.program.getSourceFiles()) {
      const dir = f.fileName.match(/^(.*node_modules[\/]effect)[\/]/)?.[1];
      if (dir) dirs.push(dir);
    }
    const shallow = Math.min(...dirs.map(d => (d.match(/node_modules/g) ?? []).length));
    for (const dir of dirs.filter(d => (d.match(/node_modules/g) ?? []).length === shallow)) {
      const manifest = join(dir, "package.json");
      if (!existsSync(manifest)) continue;
      const { name: pkg, version } = JSON.parse(readFileSync(manifest, "utf8"));
      if (pkg === "effect" && version) {
        const [major, minor] = version.split(".");
        if (`${major}.${minor}` !== "4.1") {
          throw this.fail(node, `the project resolves \`effect\` ${version}, but the model is pinned to effect 4.1.x`);
        }
        // The installed package is the comparison's oracle: a tarball that only
        // reports version 4.1.5 would prove the fake's semantics, not Effect's.
        const bad = effectIntegrity(dir);
        if (bad) {
          throw this.fail(node, `the project's \`effect\` is an unrecognised \`effect\` package — \`${bad}\` does not match the official effect 4.1.5 release it must be`);
        }
      }
    }
    // Set after the loop: a thrown refusal must not mark the check done, or later
    // exports in the same batch would skip it.
    this.effectChecked = true;
  }

  // `cond ? Effect.succeed(x) : Effect.fail(e)` types as a union of `Effect`s;
  // `never` members contribute nothing, so exactly one non-never answer
  // per position unifies (more is a union the subset can't express).
  effectUnionOf(type, node) {
    if (!type?.isUnion?.()) return undefined;
    const parts = { a: [], e: [] };
    for (const member of type.types) {
      const eff = this.effectOf(member, node);
      if (!eff) return undefined;
      for (const key of ["a", "e"]) {
        if (!(eff[key].flags & ts.TypeFlags.Never)) parts[key].push(eff[key]);
      }
    }
    const unique = (list) => list.filter((t, i) => list.findIndex(u => u === t) === i);
    const a = unique(parts.a), e = unique(parts.e);
    if (a.length > 1 || e.length > 1) {
      throw this.fail(node, "a union of different `Effect` results or failures is not supported yet");
    }
    if (!a.length || !e.length) return undefined;
    return { a: a[0], e: e[0] };
  }

  // `const f = Effect.fn("n")(function* () {…}, …combinators)` / `Effect.fnUntraced` — the
  // generator and the combinators applied to its result, or `undefined`.
  effectFnOf(declaration) {
    if (!ts.isVariableDeclaration(declaration) || !declaration.initializer) return undefined;
    const found = effectFnOf(ts, this.checker, declaration.initializer);
    if (!found) return undefined;
    let [first, ...rest] = found.lists;
    let args = [...first];
    if (args[0] && ts.isStringLiteral(unwrap(args[0]))) args = args.slice(1);
    if (rest.length) {
      if (args.length) throw this.fail(declaration, `\`Effect.${found.member}\` takes a name and then the generator`);
      args = [...rest[0]];
      if (rest.length > 1) throw this.fail(declaration, `\`Effect.${found.member}\` can't be chained further`);
    }
    const gen = args[0] && unwrap(args[0]);
    if (!gen || !(ts.isFunctionExpression(gen) || ts.isArrowFunction(gen))) {
      throw this.fail(declaration, `\`Effect.${found.member}\` needs a generator function`);
    }
    return { gen, combinators: args.slice(1) };
  }

  // The model is written against `bignumber.js` 11.1.x: like `effectVersion`,
  // the installed package is the Node comparison's oracle, so it must be the
  // pinned release byte for byte — a lookalike must never stand in for it.
  bignumberVersion(node) {
    // Verified per resolved package directory, not once per translator: a
    // project with nested `node_modules` can hold several `bignumber.js`
    // copies, and every one a declaration resolves to is checked.
    const verified = (this.bignumberChecked ??= new Set());
    for (const f of this.program.getSourceFiles()) {
      const dir = f.fileName.match(/^(.*node_modules[\/]bignumber\.js)[\/]/)?.[1];
      if (!dir || verified.has(dir)) continue;
      const manifest = join(dir, "package.json");
      if (existsSync(manifest)) {
        const { name: pkg, version } = JSON.parse(readFileSync(manifest, "utf8"));
        if (pkg === "bignumber.js" && version) {
          const [major, minor] = version.split(".");
          if (`${major}.${minor}` !== "11.1") {
            throw this.fail(node, `the project resolves \`bignumber.js\` ${version}, but the model is pinned to bignumber.js 11.1.x`);
          }
          const bad = bignumberIntegrity(dir);
          if (bad) {
            throw this.fail(node, `the project's \`bignumber.js\` is an unrecognised \`bignumber.js\` package — \`${bad}\` does not match the official bignumber.js 11.1.5 release it must be`);
          }
        }
      }
      verified.add(dir);
    }
  }

  taggedErrorOf(declaration) { return taggedErrorOf(ts, declaration); }

  // The declaration and tag of a `TaggedError` class type, or `undefined`.
  taggedErrorOfType(type) {
    const decl = type.symbol?.declarations?.find(d => taggedErrorOf(ts, d));
    return decl ? { decl, info: taggedErrorOf(ts, decl) } : undefined;
  }

  // The structure a `TaggedError` class becomes: `«_tag»` plus its declared fields. Also
  // registers the `Failure` constructor that wraps it.
  declareTaggedError(declaration, type, node) {
    const known = this.taggedErrors.get(declaration);
    if (known) return known.lean;
    const info = taggedErrorOf(ts, declaration);
    // The package's own error classes keep one name however the package is installed.
    const lean = info.builtin ? `Proofci.Package.effect.${info.tag}` : this.leanTypeName(declaration);
    const fields = this.taggedFields(info, declaration, node);
    const text = [`structure ${lean} where`, `  «_tag» : Js.Str`,
      ...fields.map(f => `  ${name(f.name)} : ${f.optional ? `(Option ${f.lean})` : f.lean}`),
      "deriving DecidableEq, Repr"].join("\n");
    this.typeTexts.add(text);
    this.order.push(text);
    this.leanNames.add(lean);
    this.typeOwners.set(lean, declaration);
    this.shaped.push({ type, node });
    const entry = { lean, tag: info.tag, ctor: name(declaration.name.text), fields, declaration };
    this.taggedErrors.set(declaration, entry);
    this.failures.set(info.tag, entry);
    return lean;
  }

  taggedFields(info, declaration, node) {
    if (info.schema) {
      return info.schema.properties.map(p => {
        if (!ts.isPropertyAssignment(p) || !ts.isIdentifier(p.name)) {
          throw this.fail(p, "`TaggedError` fields must be plain `name: Schema.X` entries");
        }
        return { name: p.name.text, node: p, ...this.schemaField(p.initializer, p) };
      });
    }
    if (info.literal) {
      return info.literal.members.map(m => {
        if (!ts.isPropertySignature(m) || !ts.isIdentifier(m.name) || !m.type) {
          throw this.fail(m, "`TaggedError` fields must be plain `name: T` entries");
        }
        const type = this.checker.getTypeAtLocation(m);
        return { name: m.name.text, node: m, lean: this.type(type, m), optional: Boolean(m.questionToken), desc: this.describe(type, m) };
      });
    }
    return [];
  }

  schemaField(expr, node) {
    expr = unwrap(expr);
    const callOf = name => ts.isCallExpression(expr) && ts.isPropertyAccessExpression(expr.expression)
      && ts.isIdentifier(expr.expression.expression) && expr.expression.expression.text === "Schema" && expr.expression.name.text === name;
    if (ts.isPropertyAccessExpression(expr) && ts.isIdentifier(expr.expression) && expr.expression.text === "Schema") {
      const lean = SCHEMA_FIELDS[expr.name.text];
      if (!lean) throw this.fail(expr, `\`Schema.${expr.name.text}\` is not supported as a \`TaggedError\` field yet`);
      const desc = { "Js.Str": { kind: "string" }, "Js.Num": { kind: "number" }, "Bool": { kind: "boolean" } }[lean];
      return { lean, optional: false, desc };
    }
    if (callOf("Defect") && expr.arguments.length === 0) {
      // The exception domain the async model has is an `Error`'s `name` and `message`.
      // `Schema.Defect` is wider in TypeScript; construction is restricted to a caught
      // error value in `errorParts`, so this never claims an arbitrary thrown payload.
      return { lean: "Js.Exn", optional: false, desc: { kind: "error" } };
    }
    if (callOf("optional") && expr.arguments.length >= 1) {
      return { ...this.schemaField(expr.arguments[0], node), optional: true };
    }
    if (callOf("optionalWith") && expr.arguments.length >= 1) return this.schemaField(expr.arguments[0], node);
    if (callOf("Array") && expr.arguments.length === 1) {
      const inner = this.schemaField(expr.arguments[0], node);
      if (inner.optional) throw this.fail(expr, "`Schema.Array` of an optional field is not supported yet");
      return { lean: `(List ${inner.lean})`, optional: false, desc: { kind: "array", item: inner.desc } };
    }
    if (callOf("Literal") && expr.arguments.length === 1 && ts.isStringLiteral(unwrap(expr.arguments[0]))) {
      return { lean: "Js.Str", optional: false, desc: { kind: "string" } };
    }
    if (callOf("Literals") && expr.arguments.length === 1) {
      const arg = unwrap(expr.arguments[0]);
      const elements = ts.isArrayLiteralExpression(arg) ? arg.elements.map(unwrap) : [arg];
      const kinds = new Set(elements.map(e => ts.isStringLiteral(e) ? "string" : ts.isNumericLiteral(e) ? "number" : null));
      if (kinds.has(null) || kinds.size !== 1) throw this.fail(expr, "`Schema.Literals` must hold string or number literals only");
      return kinds.has("string") ? { lean: "Js.Str", optional: false, desc: { kind: "string" } } : { lean: "Js.Num", optional: false, desc: { kind: "number" } };
    }
    if (callOf("fromKey") && expr.arguments.length >= 2) return this.schemaField(expr.arguments[1], node);
    const member = ts.isCallExpression(expr) && ts.isPropertyAccessExpression(expr.expression) ? expr.expression.name.text : expr.getText();
    throw this.fail(expr, `\`Schema.${member}\` is not supported as a \`TaggedError\` field yet`);
  }

  // The `Failure` constructors of an error type (a `TaggedError` class or a union of them).
  failureEntries(type, node) {
    if (!type || type.flags & ts.TypeFlags.Never) return [];
    const members = type.isUnion() ? type.types : [type];
    return members.map(member => {
      const found = this.taggedErrorOfType(member);
      if (!found) throw this.fail(node, `the error type \`${this.checker.typeToString(member)}\` is not a \`Schema.TaggedError\` or \`Data.TaggedError\` class`);
      this.declareTaggedError(found.decl, member, node);
      return this.taggedErrors.get(found.decl);
    });
  }

  // The field terms of `new E({…})`, in the structure's field order (`«_tag»` is not one).
  errorParts(node, entry, scope, env, lines) {
    const arg = node.arguments?.[0] && unwrap(node.arguments[0]);
    const defect = (value, at) => {
      const caught = scope.caughtVariable(value);
      const state = caught && env.get(scope.symbol(caught));
      if (!state?.exn) {
        throw this.fail(at, "a `Schema.Defect` field is only supported when it carries the caught `Error` unchanged — other thrown payloads are outside the model");
      }
      return state.lean;
    };
    return entry.fields.map(f => {
      if (arg && ts.isObjectLiteralExpression(arg)) {
        const prop = arg.properties.find(p => (ts.isPropertyAssignment(p) || ts.isShorthandPropertyAssignment(p)) && ts.isIdentifier(p.name) && p.name.text === f.name);
        if (prop) {
          const value = ts.isShorthandPropertyAssignment(prop) ? prop.name : prop.initializer;
          if (f.desc?.kind === "error") return defect(value, value);
          return ts.isShorthandPropertyAssignment(prop) ? scope.expression(prop.name, env, lines) : scope.convert(prop.initializer, scope.typeOf(prop.initializer), env, lines);
        }
      } else if (arg) {
        if (f.desc?.kind === "error") throw this.fail(node, "a `Schema.Defect` field needs the caught `Error` passed by name");
        return `${scope.expression(arg, env, lines)}.${name(f.name)}`;
      }
      if (f.optional) return "none";
      throw this.fail(node, `\`new ${entry.declaration.name.text}\` needs a value for \`${f.name}\``);
    });
  }

  // A `Failure` term for a `TaggedError` expression: `new E({…})` or an error value.
  failureTerm(node, scope, env, lines) {
    node = unwrap(node);
    const type = scope.typeOf(node);
    const found = this.taggedErrorOfType(type);
    if (!found) throw this.fail(node, "a typed failure must be a `Schema.TaggedError` or `Data.TaggedError` instance");
    this.declareTaggedError(found.decl, type, node);
    const entry = this.taggedErrors.get(found.decl);
    if (ts.isNewExpression(node)) {
      const parts = this.errorParts(node, entry, scope, env, lines);
      return `(Proofci.Effects.Failure.${entry.ctor} ⟨${leanString(entry.tag)}${parts.length ? `, ${parts.join(", ")}` : ""}⟩)`;
    }
    return `(Proofci.Effects.Failure.${entry.ctor} ${scope.convert(node, type, env, lines)})`;
  }

  failureDescribe(entry) {
    return {
      tag: entry.tag, ctor: entry.ctor, lean: entry.lean,
      fields: entry.fields.map(f => ({ name: f.name, lean: name(f.name), optional: Boolean(f.optional),
        type: f.optional && f.desc?.kind !== "optional" ? { kind: "optional", inner: f.desc } : f.desc })),
    };
  }

  // The `errors` list of a signature's `effect` result: the `TaggedError` classes its own `E` names.
  failureDescribes(type, node) {
    return this.failureEntries(type, node).map(e => this.failureDescribe(e));
  }

  nullish(type) {
    return type.types.some(t => t.flags & (ts.TypeFlags.Null | ts.TypeFlags.Undefined));
  }

  signature(declaration) {
    const fn = this.bodyOf(declaration);
    const purry = this.purryInfo.get(declaration);
    // A `purry`-dispatched target is exposed by its declared data-first
    // overload — the implementation's own parameters are the dispatcher's
    // (`valueOrLimits: number | Limits` unions), not what a caller passes.
    const call = purry?.first ?? fn;
    const signature = this.checker.getSignatureFromDeclaration(call);
    const effFn = this.effectFnOf(declaration);
    const declSignature = effFn && this.checker.getTypeAtLocation(declaration.name).getCallSignatures()[0];
    const written = effFn ? declSignature.getReturnType() : signature.getReturnType();
    const effT = this.effectOf(written, declaration);
    return {
      file: relative(this.root, realpathSync(declaration.getSourceFile().fileName)),
      exported: Boolean(ts.getCombinedModifierFlags(declaration) & ts.ModifierFlags.Export),
      name: declaration.name.text,
      lean: this.functions.get(declaration).lean,
      params: call.parameters.map(p => {
        const declared = this.checker.getTypeAtLocation(p);
        const collapsible = !p.initializer && p.questionToken && hasNullAndUndefined(declared);
        const bodyType = p.initializer || collapsible ? withoutUndefined(this.checker, declared) ?? declared : declared;
        const described = this.describe(bodyType, p);
        if (collapsible) { described.both = true; described.omittable = true; }
        return p.initializer ? { kind: "optional", nothing: "undefined", inner: described } : described;
      }),
      result: effT ? { kind: "effect", value: this.describe(effT.a, fn), errors: this.failureDescribes(effT.e, fn) }
        : this.describe(this.isAsync(fn) ? this.promised(written, fn) : written, fn),
      ...(this.isAsync(fn) || effT ? { async: true } : {}),
      ...(purry?.last ? { overloads: [this.overloadSignature(purry)] } : {}),
    };
  }

  // The data-last call form of a `purry`-dispatched target: its parameters are
  // the overload's extra arguments plus the data the returned function takes,
  // so the Node comparison calls `f(extras…)(data)` — `curried` splits the
  // input list.
  overloadSignature(info) {
    const over = info.last;
    const signature = this.checker.getSignatureFromDeclaration(over);
    const inner = signature.getReturnType().getCallSignatures()[0];
    // The dispatcher's own emitted name: when the worker already declares
    // another export, the `f.last` wrapper is written under the dispatcher's
    // name, not the worker's.
    const lean = info.lean;
    const data = inner.getParameters()[0];
    const described = (type, node) => {
      const collapsible = !node.initializer && node.questionToken && hasNullAndUndefined(type);
      const bodyType = node.initializer || collapsible ? withoutUndefined(this.checker, type) ?? type : type;
      const d = this.describe(bodyType, node);
      if (collapsible) { d.both = true; d.omittable = true; }
      return node.initializer ? { kind: "optional", nothing: "undefined", inner: d } : d;
    };
    return {
      lean: `${lean}.last`,
      curried: over.parameters.length,
      params: [
        ...over.parameters.map(p => described(this.checker.getTypeAtLocation(p), p)),
        described(this.checker.getTypeOfSymbolAtLocation(data, over), over),
      ],
      result: this.describe(inner.getReturnType(), over),
    };
  }

  // The string literals of a literal-union type (the enum it translates to), or
  // `undefined` when it isn't one. A single string literal is a one-member union.
  literalTags(type) {
    const bare = this.checker.getNonNullableType?.(type) ?? type;
    if (bare.isStringLiteral?.()) return [bare.value];
    if (bare.isUnion?.() && bare.types.every(t => t.isStringLiteral?.())) return bare.types.map(t => t.value);
    return undefined;
  }

  shape(type) {
    const symbol = type.aliasSymbol ?? type.symbol;
    if (symbol?.name === "__type" || symbol?.name === "__object") return this.declareAnonymous(type, symbol.declarations?.[0]);
    const declaration = symbol?.declarations?.[0];
    if (!declaration) return undefined;
    return this.typeTable().get(declaration.typeParameters?.length ? this.instantiation(declaration, type, declaration).key : declaration);
  }

  // ------------------------------------------------------------ constants

  literal(node) {
    node = unwrap(node);
    if (ts.isNumericLiteral(node)) return Number(node.text);
    if (ts.isBigIntLiteral(node)) return undefined;
    if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(unwrap(node.operand))) {
      return -Number(unwrap(node.operand).text);
    }
    return undefined;
  }

  number(value, node) {
    if (Number.isSafeInteger(value) && !this.doubles) {
      return `(Js.lit (${value}))`;
    }
    if (!this.doubles) throw this.fail(node, `the number ${value} is not a safe integer`);
    return `(Js.Dbl.lit ${bitsOf(value)})`;
  }

  // Whether the type's translation differs between safe-integer and double
  // mode: anything containing `number` (at any depth) does.
  mentionsNumber(type, node, seen = new Set(), depth = 0) {
    if (depth > 24) return true; // gave up recursing: treat as mode-specific rather than share wrongly
    if (seen.has(type)) return false;
    seen.add(type);
    if (type.flags & ts.TypeFlags.NumberLike) return true;
    if (type.isUnionOrIntersection()) return type.types.some(t => this.mentionsNumber(t, node, seen, depth + 1));
    if (this.checker.isArrayType(type)) return this.mentionsNumber(this.checker.getTypeArguments(type)[0], node, seen, depth + 1);
    if (!(type.flags & ts.TypeFlags.Object)) return false;
    for (const p of this.checker.getPropertiesOfType(type)) {
      // `fields` drops anything but plain fields (index signatures, methods),
      // so their `number`s don't differ between modes either.
      const decl = p.valueDeclaration;
      if (!decl || !(ts.isPropertySignature(decl) || ts.isPropertyAssignment(decl) || ts.isShorthandPropertyAssignment(decl))) continue;
      if (this.mentionsNumber(this.checker.getTypeOfSymbol(p), node, seen, depth + 1)) return true;
    }
    if (type.objectFlags & ts.ObjectFlags.Reference) {
      for (const arg of this.checker.getTypeArguments(type) ?? []) {
        if (this.mentionsNumber(arg, node, seen, depth + 1)) return true;
      }
    }
    // Only a pure `{[k: string]: v}` translates as a `Js.Dict`, so only its
    // index signature can differ between modes; named records drop it.
    const dict = this.dictRecord(type);
    return dict !== undefined && this.mentionsNumber(dict, node, seen, depth + 1);
  }

  // ------------------------------------------------------------ functions

  // Only module-level functions: a local one could capture local variables.
  resolve(node) {
    if (!node) return undefined;
    if (ts.isFunctionDeclaration(node) && ts.isSourceFile(node.parent)) return node;
    if (ts.isVariableDeclaration(node) && ts.isSourceFile(node.parent.parent.parent)) return node;
    return undefined;
  }

  // The action doesn't install dependencies, so a listed call's module may be
  // missing. Its declaration then comes from the policy, which a pull request
  // can't change. An installed module keeps its own types, and they must match.
  assumedProgram(options, assumes) {
    const missing = new Map();
    for (const { call, signature } of assumes) {
      const [module, fn] = call.split("::");
      if (ts.resolveModuleName(module, this.files[0], options, ts.sys).resolvedModule) continue;
      missing.set(module, [...missing.get(module) ?? [], `  export function ${fn}${signature};`]);
    }
    if (!missing.size) return ts.createProgram(this.files, options, withSources(ts.createCompilerHost(options), this.rewritten));
    const path = join(this.root, "__proofci_assumed__.d.ts");
    const text = [...missing].map(([module, lines]) => `declare module ${JSON.stringify(module)} {\n${lines.join("\n")}\n}`).join("\n");
    const host = withSources(ts.createCompilerHost(options), this.rewritten);
    const { getSourceFile, fileExists, readFile } = host;
    host.getSourceFile = (name, ...rest) => (name === path ? ts.createSourceFile(name, text, ts.ScriptTarget.Latest) : getSourceFile.call(host, name, ...rest));
    host.fileExists = name => name === path || fileExists.call(host, name);
    host.readFile = name => (name === path ? text : readFile.call(host, name));
    return ts.createProgram([...this.files, path], options, host);
  }

  // What a function leaves to inference, as the types it should write. A written
  // type is the contract a reviewer sees, and inference would change it silently.
  // Callbacks written in place take their types from the call, so aren't checked.
  untyped(declaration) {
    const fn = this.bodyOf(declaration);
    if (!fn || declaration.type || this.effectFnOf(declaration)) return [];
    const missing = fn.parameters.filter(p => !p.type)
      .map(p => `\`${p.name.getText()}: ${this.checker.typeToString(this.checker.getTypeAtLocation(p))}\``);
    if (fn.type) return missing;
    const signature = this.checker.getSignatureFromDeclaration(fn);
    return [...missing, `a return type of \`${this.checker.typeToString(this.checker.getReturnTypeOfSignature(signature))}\``];
  }

  // The declaration carrying the body when `declaration` is one of a function's
  // overload signatures: the signatures declare the callable shapes, the one
  // implementation declaration is what runs.
  implementation(declaration) {
    if (!declaration || !ts.isFunctionDeclaration(declaration) || declaration.body) return declaration;
    const symbol = declaration.name && this.checker.getSymbolAtLocation(declaration.name);
    const impls = (symbol?.declarations ?? []).filter(d => ts.isFunctionDeclaration(d) && d.body);
    return impls.length === 1 ? impls[0] : declaration;
  }

  // The declared overload signatures sibling to an implementation declaration.
  overloadsOf(declaration) {
    const symbol = declaration.name && this.checker.getSymbolAtLocation(declaration.name);
    return (symbol?.declarations ?? []).filter(d => ts.isFunctionDeclaration(d) && !d.body);
  }

  // Whether `callee` resolves — through its symbol, never its spelling — to a
  // dispatch helper remeda ships (`purry`, `purryN`, `purryOn`, the `lazy`
  // family). Returns { name, lazy }: `lazy` helpers attach `.lazy` metadata the
  // model cannot see, so their calls are refused rather than approximated.
  remedaHelper(callee) {
    const text = callee.text;
    if (!/^(purry|purry\d|purryWithLazy\d|purryOn|lazy|withLazyImplementation|makeStoppable|iterableDataFirst)$/.test(text)) return undefined;
    let symbol = this.checker.getSymbolAtLocation(callee);
    if (symbol && symbol.flags & ts.SymbolFlags.Alias) symbol = this.checker.getAliasedSymbol(symbol);
    const site = this.resolve(symbol?.declarations?.[0]);
    if (!site) return undefined;
    const file = site.getSourceFile().fileName.split(sep).join("/");
    // Only the pinned remeda release's helper file — an installed package or a
    // byte-identical vendored copy — is the dispatch the model assumes.
    const helper = remedaHelperFile(file);
    if (helper.recognized && !helper.trusted) {
      return { name: text, impostor: true,
        reason: `${helper.reason} — the \`purry\` dispatch would be checked against a look-alike` };
    }
    if (!helper.trusted) return undefined;
    // `purryWithLazyN` is `purryN` plus a `lazy` factory it writes onto the
    // data-last function for `pipe`; called directly, both call forms run the
    // implementation exactly as `purryN`'s do, so only `pipe` (never modelled)
    // could tell them apart.
    const lazy = !/^(purry\d*|purryWithLazy\d)$/.test(text);
    return { name: text, lazy,
      reason: `\`${text}\` is a remeda \`lazy\`/\`purryOn\`-style dispatch helper: its \`pipe\` fusion metadata has no model yet` };
  }

  // The first call to a remeda `lazy` helper inside `node`, when there is one.
  lazyCheck(node) {
    let found;
    const visit = n => {
      if (found) return;
      if (ts.isCallExpression(n) && ts.isIdentifier(n.expression) && this.remedaHelper(n.expression)?.lazy) found = n.expression;
      ts.forEachChild(n, visit);
    };
    ts.forEachChild(node, visit);
    if (found) throw this.fail(found, this.remedaHelper(found).reason);
    return undefined;
  }

  // `return purry(impl, args)` / `return purryN(impl, arguments.length, …)` as a
  // dispatcher, or undefined. The call is recognised by the symbol `purry`
  // resolves to, so an adopter's own `purry` is never special.
  purryDispatch(fn) {
    const statement = ts.isBlock(fn.body) && fn.body.statements.length === 1 ? fn.body.statements[0] : null;
    const call = statement && ts.isReturnStatement(statement) && statement.expression ? unwrap(statement.expression) : null;
    const helper = call && ts.isCallExpression(call) && ts.isIdentifier(call.expression) && this.remedaHelper(call.expression);
    if (!helper) return this.lazyCheck(fn.body ?? fn);
    if (helper.impostor) throw this.fail(call.expression, helper.reason);
    if (helper.lazy) throw this.fail(call.expression, helper.reason);
    const [workerArg, ...rest] = call.arguments;
    let workerSymbol = workerArg && ts.isIdentifier(workerArg) ? this.checker.getSymbolAtLocation(workerArg) : undefined;
    if (workerSymbol && workerSymbol.flags & ts.SymbolFlags.Alias) workerSymbol = this.checker.getAliasedSymbol(workerSymbol);
    const worker = workerSymbol && this.resolve(workerSymbol.declarations?.[0]);
    if (!worker || !this.bodyOf(worker)) throw this.fail(workerArg ?? call, "the `purry` call doesn't name an implementation function the translator can see");
    let arity;
    if (helper.name === "purry") {
      // `purry(impl, args)` dispatches on `args.length === impl.length`.
      if (rest.length !== 1) throw this.fail(call, "`purry(impl, args)` takes exactly the implementation and the argument array");
      arity = this.bodyOf(worker).parameters.filter(p => !p.initializer && !p.questionToken && !p.dotDotDotToken).length;
    } else {
      const withLazy = helper.name.startsWith("purryWithLazy");
      arity = Number(helper.name.slice(withLazy ? 13 : 5));
      if (withLazy) {
        // The `lazy` factory is only stored on the data-last function. An
        // identifier is evaluated with no effects, so the model can skip it.
        const lazyArg = rest.shift();
        if (!lazyArg || !ts.isIdentifier(unwrap(lazyArg))) throw this.fail(lazyArg ?? call, `\`${helper.name}\` is only modelled when its \`lazy\` argument is a name`);
      }
      const [count, ...args] = rest;
      const lengthRead = count && ts.isPropertyAccessExpression(unwrap(count)) && unwrap(count).name.text === "length"
        && ts.isIdentifier(unwrap(count).expression) && unwrap(count).expression.text === "arguments";
      if (!lengthRead) {
        throw this.fail(call, withLazy ? `\`${helper.name}\` is only modelled when its third argument is \`arguments.length\``
          : `\`${helper.name}\` is only modelled when its second argument is \`arguments.length\``);
      }
      if (args.length !== arity) throw this.fail(call, `\`${helper.name}\` passes ${args.length} argument(s); the dispatch needs exactly ${arity}`);
      if (!args.every(a => ts.isIdentifier(unwrap(a)))) throw this.fail(call, `\`${helper.name}\` can only dispatch on the dispatcher's own parameters`);
    }
    return { worker, arity };
  }

  // An overloaded export whose implementation is `return purry*(impl, …)`. The
  // implementation is emitted under the exported name — it is what the
  // data-first call runs — and each declared overload gives one call form:
  // arity `impl.length` is data-first (`impl(...args)`), arity `impl.length - 1`
  // is data-last (`data => impl(data, ...args)`), emitted as `<f>.last`.
  declarePurry(declaration, { worker, arity }) {
    const overloads = this.overloadsOf(declaration);
    let firsts = overloads.filter(d => d.parameters.length === arity);
    let lasts = overloads.filter(d => d.parameters.length === arity - 1);
    if (overloads.length !== firsts.length + lasts.length) {
      throw this.fail(declaration, `\`${declaration.name.text}\` is overloaded and its declared signatures don't pick one data-first and at most one data-last call form`);
    }
    // The dispatch runs on `arguments.length` alone, so overloads of one arity
    // differ only in their types (`add(bigint, bigint)` beside `add(number,
    // number)`). The model is the implementation, so it covers the one overload
    // whose types are the implementation's; a call the compiler resolves to
    // another is refused at the call site.
    if (firsts.length > 1) firsts = this.purryMatching(declaration, worker, firsts, false);
    if (lasts.length > 1) lasts = this.purryMatching(declaration, worker, lasts, true);
    if (!firsts.length && !overloads.length) {
      // Not overloaded at all: the implementation's own signature is the
      // data-first form.
      const lean = this.declareFunction(worker, declaration.name.text);
      this.functions.set(declaration, { ...this.functions.get(worker), lean });
      return lean;
    }
    if (!firsts.length) {
      throw this.fail(declaration, `\`${declaration.name.text}\` declares no data-first overload of arity ${arity} for its \`purry\` dispatch`);
    }
    const workerFn = this.bodyOf(worker);
    const declaredEarlier = this.functions.has(worker);
    const declared = this.declareFunction(worker, declaration.name.text);
    let lean;
    if (!declaredEarlier) {
      lean = declared;
      this.functions.set(declaration, this.functions.get(worker));
    } else {
      // The worker already declares another export's name: this export is an
      // alias over its own data-first signature, not a second definition.
      lean = this.leanName(declaration, declaration.name.text);
      const signature = this.checker.getSignatureFromDeclaration(firsts[0]);
      const params = signature.getParameters();
      const names = [...params.map((p, i) => this.purryArg(name(p.name), workerFn, i)),
        ...workerFn.parameters.slice(params.length).map(() => "none")];
      const header = params.map(p => `(${name(p.name)} : ${this.type(this.checker.getTypeOfSymbolAtLocation(p, firsts[0]), firsts[0])})`);
      const result = this.type(signature.getReturnType(), firsts[0]);
      const generics = this.generics(workerFn);
      this.order.push([this.sourceMark(firsts[0]),
        `def ${lean} ${[...generics, ...header].join(" ")} : Result ${result} := ${declared} ${names.join(" ")}`].join("\n"));
      this.functions.set(declaration, { lean });
    }
    for (const first of firsts) this.overloadNames.set(first, lean);
    if (lasts.length) {
      const over = lasts[0];
      const signature = this.checker.getSignatureFromDeclaration(over);
      const inner = signature.getReturnType().getCallSignatures()[0];
      const extras = signature.getParameters();
      if (!inner || inner.getParameters().length !== 1) {
        throw this.fail(over, `\`${declaration.name.text}\`'s data-last overload doesn't return a function of the data alone`);
      }
      const workerFn = this.bodyOf(worker);
      const generics = this.generics(workerFn);
      const params = extras.map(p => `(${name(p.name)} : ${this.type(this.checker.getTypeOfSymbolAtLocation(p, over), over)})`);
      const data = inner.getParameters()[0];
      const result = this.type(inner.getReturnType(), over);
      const workerCall = lean === declared;
      const names = [name(data.name), ...extras.map(p => name(p.name))]
        .map((v, i) => workerCall ? this.purryArg(v, workerFn, i) : v);
      names.push(...workerFn.parameters.slice(names.length).map(() => "none"));
      this.order.push([this.sourceMark(over),
        `def ${lean}.last ${[...generics, ...params, `(${name(data.name)} : ${this.type(this.checker.getTypeOfSymbolAtLocation(data, over), over)})`].join(" ")}`
        + ` : Result ${result} := ${lean} ${names.join(" ")}`].join("\n"));
      this.overloadNames.set(over, `${lean}.last`);
    }
    this.purryInfo.set(declaration, { first: firsts[0] ?? null, last: lasts[0] ?? null, worker, arity, lean });
    return lean;
  }

  // Of several same-arity overloads, the one whose parameter and result types
  // translate to the implementation's (for a data-last overload: its extra
  // arguments, then the data its returned function takes). Probing a type may
  // declare it, so every probe is rolled back; only an exact match is kept.
  purryMatching(declaration, worker, overloads, last) {
    const workerFn = this.bodyOf(worker);
    const probe = (types, node) => {
      const state = this.typeState();
      try { return types.map(t => this.type(t, node)).join(" → "); } catch (error) {
        if (!(error instanceof Unsupported)) throw error;
        return undefined;
      } finally { this.restoreTypeState(state); }
    };
    const workerSignature = this.checker.getSignatureFromDeclaration(workerFn);
    const wanted = probe([...workerFn.parameters.map(p => this.checker.getTypeAtLocation(p)), workerSignature.getReturnType()], workerFn);
    const matching = wanted === undefined ? [] : overloads.filter(over => {
      const signature = this.checker.getSignatureFromDeclaration(over);
      let params = signature.getParameters();
      let result = signature.getReturnType();
      if (last) {
        const inner = result.getCallSignatures()[0];
        if (!inner || inner.getParameters().length !== 1) return false;
        params = [inner.getParameters()[0], ...params];
        result = inner.getReturnType();
      }
      if (params.length !== workerFn.parameters.length) return false;
      return probe([...params.map(p => this.checker.getTypeOfSymbolAtLocation(p, over)), result], over) === wanted;
    });
    if (matching.length !== 1) {
      throw this.fail(declaration, `\`${declaration.name.text}\` is overloaded and its declared signatures don't pick one data-first and at most one data-last call form`);
    }
    for (const over of overloads) if (over !== matching[0]) this.unmodelledOverloads.add(over);
    return matching;
  }

  // A call argument for a purry worker whose parameter at `index` is optional
  // is wrapped `some`, matching the `Option` slot the implementation declares.
  purryArg(value, workerFn, index) {
    const p = workerFn.parameters[index];
    return p && (p.questionToken || p.initializer) ? `(some ${value})` : value;
  }

  bodyOf(declaration) {
    if (ts.isFunctionDeclaration(declaration)) return declaration;
    const init = declaration.initializer && unwrap(declaration.initializer);
    if (init && (ts.isArrowFunction(init) || ts.isFunctionExpression(init))) return init;
    const effFn = init && ts.isCallExpression(init) && this.effectFnOf(declaration);
    if (effFn) return effFn.gen;
    return undefined;
  }

  // A call back into a function still being declared closes a cycle: every function on the stack from it
  // up is one `mutual` block, emitted when its first member is done.
  closeCycle(declaration) {
    const members = this.current.slice(this.current.indexOf(declaration));
    const groups = new Set(members.map(d => this.functions.get(d).group).filter(Boolean));
    const group = { root: declaration, lines: [] };
    for (const g of groups) {
      group.lines.push(...g.lines);
      if (this.current.indexOf(g.root) < this.current.indexOf(group.root)) group.root = g.root;
    }
    for (const [d, entry] of this.functions) if (members.includes(d) || groups.has(entry.group)) Object.assign(entry, { group, recursive: true });
  }

  // Declares a function and everything it reaches, callees first.
  declareFunction(declaration, asName = undefined) {
    declaration = this.implementation(declaration);
    const known = this.functions.get(declaration);
    if (known && known.dbl !== undefined && Boolean(known.dbl) !== Boolean(this.doubles)) {
      throw this.fail(declaration, `\`${declaration.name.text}\` is used from both safe-integer and double code — give each mode its own copy`);
    }
    if (known?.pending) {
      known.recursive = true;
      if (this.current.indexOf(declaration) < this.current.length - 1) this.closeCycle(declaration);
      return known.lean;
    }
    // A done member of a `mutual` block still open is part of a cycle through the stack too.
    if (known?.group && this.functions.get(known.group.root).pending) this.closeCycle(known.group.root);
    if (known) return known.lean;
    this.checkFile(declaration.getSourceFile());
    this.checkDeclaration(declaration);
    const fn = this.bodyOf(declaration);
    if (!fn || !fn.body) throw this.fail(declaration, "this function has no body to translate");
    if (!asName) {
      const dispatch = this.purryDispatch(fn);
      if (dispatch) return this.declarePurry(declaration, dispatch);
    }
    const missing = this.requireTypes ? this.untyped(declaration) : [];
    if (missing.length) throw this.fail(declaration, `add ${missing.join(" and ")}: functions a guarantee reaches must write out their types`);
    const effFn = this.effectFnOf(declaration);
    if (fn.asteriskToken && !effFn) throw this.fail(fn, "generators are not supported");
    const isAsync = this.isAsync(fn);
    const signature = effFn ? this.checker.getTypeAtLocation(declaration.name).getCallSignatures()[0] : this.checker.getSignatureFromDeclaration(fn);
    const written = effFn ? signature.getReturnType() : this.checker.getReturnTypeOfSignature(signature);
    const effT = effFn ? this.effectOf(written, declaration) : this.effectOf(written, fn);
    const isEffect = Boolean(effT);
    if (fn.asteriskToken && !isEffect) throw this.fail(fn, "generators are not supported");
    const lean = this.leanName(declaration, asName ?? declaration.name.text);
    const entry = { lean, pending: true, recursive: false, async: isAsync || isEffect, effect: isEffect, dbl: undefined };
    this.functions.set(declaration, entry);
    this.leanNames.add(lean);
    this.current.push(declaration);
    const returns = isAsync ? this.promised(written, fn) : effT ? effT.a : written;
    if (isAsync) this.checkAsync(declaration, fn);
    else if (isEffect) this.checkEffect(declaration, fn);
    const scope = new Scope(this, fn);
    const prologue = [];
    const env = new Map();
    const params = fn.parameters.map((p, index) => scope.parameter(p, index, prologue, env));
    const generics = this.generics(fn);
    const result = this.type(returns, fn);
    if (isEffect) { scope.async = true; scope.effMode = true; scope.gen = Boolean(fn.asteriskToken); scope.effResult = result; scope.effResultType = effT.a; }
    // The mode matters only when the signature mentions `number` or a record
    // declared per numeric mode: other helpers translate identically for every
    // caller, so all modes share the one definition.
    const names = [...this.modeSpecificTypes];
    entry.dbl = [result, ...params].some(t => /Js\.(Num|Dbl)/.test(t) || names.some(n => t.includes(n))) ? this.doubles : undefined;
    const flow = scope.functionFlow(returns, result);
    const statements = ts.isBlock(fn.body) ? [...fn.body.statements] : [ts.factory.createReturnStatement(fn.body)];
    const innerBody = [...prologue, ...(ts.isBlock(fn.body) ? scope.block(statements, flow, env) : scope.returning(fn.body, flow, env))];
    const monad = isAsync || isEffect ? `Proofci.Effects.Eff ${result}` : `Result ${result}`;
    // `Effect.fn` applies its trailing combinator arguments to the generator's effect.
    const combos = effFn ? effFn.combinators.map(c => scope.effCombinator(c, env, [])) : [];
    const body = combos.length
      ? [`let m := (do`, ...innerBody.map(l => `    ${l}`), `  )`, `  ${combos.reduce((acc, c) => `((${c}) ${acc})`, "m")}`]
      : innerBody;
    const lines = [this.sourceMark(fn), `def ${lean} ${[...generics, ...params].join(" ")} : ${monad} := do`, ...body.map(l => `  ${l}`)];
    if (entry.recursive) lines.push("partial_fixpoint");
    this.current.pop();
    entry.pending = false;
    if (!entry.group) this.order.push(lines.join("\n"));
    else {
      entry.group.lines.push(lines.join("\n"));
      if (entry.group.root === declaration) {
        // Inside `mutual` the members are known only by the names they are declared with.
        const members = [...this.functions].filter(([, e]) => e.group === entry.group);
        const names = members.map(([, e]) => e.lean);
        const unqualify = t => names.reduce((t, n) => t.replace(new RegExp(`_root_\\.${n.replace(/[.*+?^${}()|[\]\\]/g, "\\$&")}(?![\\w.'»])`, "g"), n), t);
        // String literals are left as they are.
        const text = ["mutual", ...entry.group.lines, "end"].join("\n\n").split(/(js!"[^"]*")/).map((part, i) => i % 2 ? part : unqualify(part)).join("");
        this.order.push(text);
        // Each member reaches every other, so each relies on what any of them does.
        for (const by of [this.assumedBy, this.effectsBy, this.argsBy, this.constsBy]) {
          const relied = new Set(members.flatMap(([d]) => [...(by.get(d) ?? [])]));
          for (const [d] of members) by.set(d, new Set(relied));
        }
      }
    }
    return lean;
  }

  declareEffect(key, entry, signature, parameters, node, receiver) {
    const known = this.effectOps.get(key);
    if (known) return known;
    const types = [...(receiver ? ["Js.Handle"] : []), ...parameters.map(p => this.type(this.checker.getTypeOfSymbolAtLocation(p, node), node))];
    const args = types.length === 0 ? "Unit" : types.join(" × ");
    // A service method returns `Effect<A, E>`: the oracle answers `Settled` — fulfilled `A`,
    // or a declared `TaggedError` — and the call site settles it (`Js.Eff.settle`).
    const returned = signature.getReturnType();
    const effT = this.effectOf(returned, node);
    let result, returns, settled = false;
    if (effT) {
      result = `Js.Settled ${this.type(effT.a, node)} Proofci.Effects.Failure`;
      returns = { kind: "effect", value: this.describe(effT.a, node), errors: this.failureDescribes(effT.e, node) };
      settled = true;
    } else {
      const promised = this.promised(returned, node);
      result = this.type(promised, node);
      returns = this.describe(promised, node);
    }
    const op = { id: entry.id, key, kind: entry.kind, narrowed: entry.narrowed, lean: name(entry.id), args, result, settled,
      params: [...(receiver ? [{ kind: "handle", name: receiver }] : []), ...parameters.map(p => this.describe(this.checker.getTypeOfSymbolAtLocation(p, node), node))],
      returns };
    this.effectOps.set(key, op);
    return op;
  }

  // The world operation a `decode:`/`encode:` entry stands for, declared once per entry:
  // its argument is the value the program hands the schema, its answer `Settled` — the
  // schema's output type, or one of the `Effect`'s failures (`SchemaError`).
  declareSchemaEffect(entry, direction, member, key, inputType, effT, node) {
    // Not `file::name`: the Node comparison replaces a project function an `effects` key
    // names that way, and a schema constant must keep running as itself.
    const opKey = `Schema.${direction}(${key.replace("::", " ")})`;
    const known = this.effectOps.get(opKey);
    const argLean = this.type(inputType, node);
    if (known) {
      if (known.args !== argLean) throw this.fail(node, `\`${key}\` is ${direction}d from \`${known.args}\` elsewhere and \`${argLean}\` here — one \`${direction}:\` entry has one input type`);
      return known;
    }
    const [file, schemaName] = key.split("::");
    const op = { id: entry.id, key: opKey, kind: entry.kind ?? "read", lean: name(entry.id), args: argLean,
      result: `Js.Settled ${this.type(effT.a, node)} Proofci.Effects.Failure`, settled: true,
      params: [this.describe(inputType, node)],
      returns: { kind: "effect", value: this.describe(effT.a, node), errors: this.failureDescribes(effT.e, node) },
      schema: { file, name: schemaName, direction, member } };
    this.effectOps.set(opKey, op);
    return op;
  }

  // Why the narrowing in a policy entry can't be used, or nothing. `signature` must be what the compiler
  // reports for the callee as written (so a change to its type is seen), and `narrowed` may differ from it
  // only where `any` is written.
  narrowProblem(entry) {
    if (this.narrowProblems?.has(entry.call)) return this.narrowProblems.get(entry.call);
    this.narrowProblems ??= new Map();
    const settle = problem => { this.narrowProblems.set(entry.call, problem); return problem; };
    const bad = narrowingProblem(entry.signature, entry.narrowed);
    if (bad) return settle(bad);
    const [module, fn] = entry.call.split("::");
    if (!PROJECT_FILE.test(module)) {
      return settle(ts.resolveModuleName(module, this.files[0], { ...OPTIONS, paths: this.paths }, ts.sys).resolvedModule
        ? "narrowing `any` in a function of an installed package is not supported yet; its published types are used as they are" : undefined);
    }
    this.original ??= ts.createProgram(this.files, { ...OPTIONS, paths: this.paths });
    const file = this.original.getSourceFile(join(this.root, module));
    const checker = this.original.getTypeChecker();
    const declaration = file?.statements.flatMap(st => (ts.isFunctionDeclaration(st) && st.name?.text === fn ? [st]
      : ts.isVariableStatement(st) ? st.declarationList.declarations.filter(d => ts.isIdentifier(d.name) && d.name.text === fn) : []))[0];
    const body = declaration && this.bodyOf(declaration);
    if (!body) return settle(`\`${entry.call}\` is not a function of the project that can be narrowed`);
    const found = checker.signatureToString(checker.getSignatureFromDeclaration(body));
    const plainText = text => text.replace(/\s+/g, " ").trim();
    return settle(plainText(found) === plainText(entry.signature) ? undefined
      : `\`${entry.call}\` has the signature \`${found}\`, but \`effects\` lists \`${entry.signature}\` before narrowing it`);
  }

  isAsync(fn) {
    return Boolean(fn.modifiers?.some(m => m.kind === ts.SyntaxKind.AsyncKeyword));
  }

  // `Promise<T>`, from the standard library, and its `T`.
  promised(type, node) {
    const declaration = type.symbol?.declarations?.[0];
    if (type.symbol?.name !== "Promise" || !declaration || !this.program.isSourceFileDefaultLibrary(declaration.getSourceFile())) {
      throw this.fail(node, "an `async` function must have a return type of the form `Promise<T>`");
    }
    return this.checker.getTypeArguments(type)[0];
  }

  // The same rule for an `Effect` function: nothing in-process may change what it reads
  // between its `yield*`s (hazard.mjs counts `yield*` as an `await`-like suspension).
  checkEffect(declaration, fn) {
    this.usesWorld = true;
    this.hazardsOf ??= createHazards(ts, this.checker, this.program, realpathSync(this.root));
    const found = this.hazardsOf(fn);
    if (found.hazards.length) {
      const first = found.hazards[0];
      throw this.fail(first.node, `${first.message}, so the function can't be read as if nothing else ran between its \`yield*\`s`);
    }
    this.argsBy.set(declaration, new Set(found.arguments.map(a => a.name)));
    this.constsBy.set(declaration, new Set(found.constants.map(c => c.name)));
  }

  // What the trusted rule (hazard.mjs) says about an `async` function, kept for the report.
  checkAsync(declaration, fn) {
    this.usesWorld = true;
    if (fn.asteriskToken) throw this.fail(fn, "async generators are not supported");
    this.hazardsOf ??= createHazards(ts, this.checker, this.program, realpathSync(this.root));
    const found = this.hazardsOf(fn);
    if (found.hazards.length) {
      const first = found.hazards[0];
      throw this.fail(first.node, `${first.message}, so the function can't be read as if nothing else ran between its \`await\`s`);
    }
    this.argsBy.set(declaration, new Set(found.arguments.map(a => a.name)));
    this.constsBy.set(declaration, new Set(found.constants.map(c => c.name)));
  }

  // Records what the function being translated relies on, through an async call.
  noteEffects(ids, args = [], constants = []) {
    const owner = this.current.at(-1);
    if (!owner) return;
    if (!this.constsBy.has(owner)) this.constsBy.set(owner, new Set());
    for (const name of constants) this.constsBy.get(owner).add(name);
    if (!this.effectsBy.has(owner)) this.effectsBy.set(owner, new Set());
    for (const id of ids) this.effectsBy.get(owner).add(id);
    if (!this.argsBy.has(owner)) this.argsBy.set(owner, new Set());
    for (const name of args) this.argsBy.get(owner).add(name);
  }

  // The `Proofci.Effects` module: the policy's outside operations as one world, which every
  // async function in this translation runs against.
  worldBlock() {
    const ops = [...this.effectOps.values()];
    const arm = (name, body) => `  | .${name} => ${body}`;
    return [
      "namespace Proofci.Effects", "",
      // A schema operation is marked: mutation testing plants its decode-failure mutant there only.
      "inductive Op where", ...ops.map(o => `  | ${o.lean}${o.schema ? ` -- ${o.key}` : ""}`), ...(ops.length ? ["  deriving DecidableEq, Repr"] : []), "",
      // The typed-failure channel of every function in this translation: one constructor per
      // `TaggedError` class, discriminated by which class it is (the `_tag` is a field).
      // Declared first: a service method's `Res` is a `Settled` over it.
      "inductive Failure where",
      ...[...new Map([...this.taggedErrors.values()].map(e => [e.ctor, e])).values()].map(e => `  | ${e.ctor} (v : _root_.${e.lean})`),
      "  deriving DecidableEq, Repr", "",
      "@[reducible] def Arg : Op → Type", ...(ops.length ? ops.map(o => arm(o.lean, o.args)) : ["  | x => nomatch x"]), "",
      "@[reducible] def Res : Op → Type", ...(ops.length ? ops.map(o => arm(o.lean, o.result)) : ["  | x => nomatch x"]), "",
      "abbrev world : Js.World := ⟨Op, Arg, Res⟩", "",
      "abbrev Eff : Type → Type := Js.Eff world Failure", "",
      "def call (op : Op) (arg : Arg op) : Eff (Res op) := Js.Eff.call (W := world) (ε := Failure) op arg", "",
      "-- A service method's answer is an `Effect`: `callSettled` is `call` whose `reject` is the",
      "-- method's defect, the way `runPromiseExit` sees it.",
      "def callSettled (op : Op) (arg : Arg op) : Eff (Res op) := Js.Eff.callSettled (W := world) (ε := Failure) op arg", "",
      "end Proofci.Effects"].join("\n");
  }

  // An outside call the policy lists. Opaque, so a proof holds for any function of
  // this type, and it can only say more through a hypothesis in the contract.
  declareAssumed(key, signature, node) {
    const known = this.assumed.get(key);
    if (known) return known;
    const [module, fn] = key.split("::");
    const parts = signature.getParameters().map(p => this.type(this.checker.getTypeOfSymbolAtLocation(p, node), node));
    const result = this.type(signature.getReturnType(), node);
    if (result === "Unit") throw this.fail(node, `\`${key}\` returns nothing, so it can only be called for its effects`);
    const lean = `Proofci.Assumed.${module.replace(/[^A-Za-z0-9]+/g, "_")}.${name(fn)}`;
    const body = `${parts.map(() => "fun _ => ").join("")}Result.fail .undef`;
    const generics = (signature.typeParameters ?? []).map(t => ` {${name(t.symbol.name)} : Type}`).join("");
    this.order.push(`opaque ${lean}${generics} : ${[...parts, `Result ${result}`].join(" → ")} := ${body}`);
    this.assumed.set(key, lean);
    return lean;
  }

  // Records what the function being translated relies on.
  noteAssumed(keys) {
    const owner = this.current.at(-1);
    if (!owner) return;
    if (!this.assumedBy.has(owner)) this.assumedBy.set(owner, new Set());
    for (const key of keys) this.assumedBy.get(owner).add(key);
  }

  // A failed target stays as a bare declaration, so that the contract still
  // elaborates and the other targets are judged. Its theorems are never run.
  stub(declaration) {
    const fn = this.bodyOf(declaration);
    const known = this.functions.get(declaration);
    if (known) return known.lean; // already declared by an earlier caller — reuse the name
    // An overloaded dispatcher's own signature may be its untyped
    // implementation: stub its first declared overload instead so one refused
    // overload does not block unrelated targets.
    const over = this.overloadsOf(fn)[0];
    const signature = this.checker.getSignatureFromDeclaration(over ?? fn);
    const scope = new Stub(this, over ?? fn);
    const generics = this.generics(fn);
    const params = [...generics, ...(over ?? fn).parameters.map((p, index) => scope.parameter(p, index, [], new Map()))];
    const isAsync = this.isAsync(fn);
    // An `Effect.fn` declares its `Effect` on the variable, not the generator's `Generator`.
    const effFn = this.effectFnOf(declaration);
    const returned = effFn
      ? this.checker.getTypeAtLocation(declaration.name).getCallSignatures()[0].getReturnType()
      : this.checker.getReturnTypeOfSignature(signature);
    const resultSnapshot = this.typeState();
    let result, effT;
    try {
      effT = !isAsync && this.effectOf(returned, over ?? fn);
      result = this.stubType(isAsync ? this.promised(returned, over ?? fn) : effT ? effT.a : returned, over ?? fn);
    } catch (error) {
      if (!(error instanceof Unsupported) || this.contractStubs) throw error;
      this.restoreTypeState(resultSnapshot);
      this.usesHandles = true;
      result = "Js.Handle";
    }
    if (isAsync || effT) this.usesWorld = true;
    const lean = this.leanName(declaration, declaration.name.text);
    this.order.push(`axiom ${lean} ${params.join(" ")} : ${isAsync || effT ? "Proofci.Effects.Eff" : "Result"} ${result}`);
    this.leanNames.add(lean);
    return lean;
  }

  declareConstant(declaration) {
    if (this.constants.has(declaration)) return this.constants.get(declaration);
    this.checkFile(declaration.getSourceFile());
    this.checkDeclaration(declaration);
    if (!(declaration.parent.flags & ts.NodeFlags.Const)) throw this.fail(declaration, "reading a module-level `let` or `var`");
    const lean = this.leanName(declaration, declaration.name.text);
    const value = this.literal(declaration.initializer);
    if (value !== undefined) {
      // A safe-integer literal is declared once as `Js.Num`; double code reads
      // it by bits, so the one definition serves both modes.
      const dbl = !Number.isSafeInteger(value);
      const outer = this.doubles;
      this.doubles = dbl;
      try {
        this.order.push(dbl
          ? `def ${lean} : Js.Dbl := (Js.Dbl.lit ${bitsOf(value)})`
          : `def ${lean} : Js.Num := ${this.number(value, declaration)}`);
      } finally {
        this.doubles = outer;
      }
      this.constants.set(declaration, { lean, pure: true, dbl, value });
      this.leanNames.add(lean);
      return this.constants.get(declaration);
    }
    // Anything else is computed once on import, which a `Result` constant models.
    const scope = new Scope(this, declaration);
    const type = this.checker.getTypeAtLocation(declaration.name);
    const lines = [];
    const outer = this.doubles;
    this.doubles = usesDoubles(declaration, this.checker);
    try {
      const leanType = this.type(type, declaration);
      const result = scope.convert(declaration.initializer, type, new Map(), lines);
      this.order.push([`def ${lean} : Result ${leanType} := do`, ...[...lines, `Result.ok ${result}`].map(l => `  ${l}`)].join("\n"));
      const numeric = leanType === "Js.Num" || leanType === "Js.Dbl";
      const modeSpecific = numeric || this.mentionsNumber(type, declaration);
      this.constants.set(declaration, { lean, leanType, pure: false, dbl: modeSpecific ? this.doubles : undefined });
      this.leanNames.add(lean);
      return this.constants.get(declaration);
    } finally {
      this.doubles = outer;
    }
  }

  // A computed integer constant re-read for double code gets its own
  // `Result Js.Dbl` evaluation: integer arithmetic would erase `-0` and fail
  // outside the safe range, and the bridge needs a double result to prove.
  declareConstantDbl(declaration) {
    const known = this.dblConstants.get(declaration);
    if (known) return known;
    const lean = `${this.constants.get(declaration).lean}Dbl`;
    if (this.leanNames.has(lean)) {
      throw this.fail(declaration, `\`${lean}\` is taken — rename it or the constant that made it`);
    }
    const scope = new Scope(this, declaration);
    const type = this.checker.getTypeAtLocation(declaration.name);
    const lines = [];
    const outer = this.doubles;
    this.doubles = true;
    const snapshot = {
      order: this.order.length, types: this.types, dblTypes: this.dblTypes, functions: this.functions,
      constants: this.constants, typeOwners: this.typeOwners, modeSpecificTypes: this.modeSpecificTypes, leanNames: this.leanNames,
    };
    this.types = new Map(this.types);
    this.dblTypes = new Map(this.dblTypes);
    this.functions = new Map(this.functions);
    this.constants = new Map(this.constants);
    this.typeOwners = new Map(this.typeOwners);
    this.modeSpecificTypes = new Set(this.modeSpecificTypes);
    this.leanNames = new Set(this.leanNames);
    try {
      const leanType = this.type(type, declaration);
      const result = scope.convert(declaration.initializer, type, new Map(), lines);
      this.order.push([`def ${lean} : Result ${leanType} := do`, ...[...lines, `Result.ok ${result}`].map(l => `  ${l}`)].join("\n"));
      this.dblConstants.set(declaration, lean);
      this.leanNames.add(lean);
      return lean;
    } catch (error) {
      // A failed re-evaluation must not leak the names it registered.
      this.order.length = snapshot.order;
      this.types = snapshot.types;
      this.dblTypes = snapshot.dblTypes;
      this.functions = snapshot.functions;
      this.constants = snapshot.constants;
      this.typeOwners = snapshot.typeOwners;
      this.modeSpecificTypes = snapshot.modeSpecificTypes;
      this.leanNames = snapshot.leanNames;
      throw error;
    } finally {
      this.doubles = outer;
    }
  }
}

// Only the signature of a failed target: its body may be what failed.
class Stub {
  constructor(translator, fn) { this.t = translator; this.checker = translator.checker; this.fn = fn; }

  parameter(p, index) {
    const type = this.checker.getTypeAtLocation(p);
    const lean = this.t.stubType(type, p);
    if (p.initializer) return `(${ts.isIdentifier(p.name) ? `${p.name.text}_arg` : `arg${index}`} : (Option ${lean}))`;
    return `(${ts.isIdentifier(p.name) ? local(p.name.text) : `arg${index}`} : ${lean})`;
  }
}

// Translates one function body. `env` maps a variable's symbol to how it reads
// in the current branch, which is how narrowing reaches the Lean output.
// The binary64 bits of a JavaScript number, for `Js.Dbl.lit`.
function bitsOf(value) {
  const view = new DataView(new ArrayBuffer(8));
  view.setFloat64(0, value);
  return `0x${view.getBigUint64(0).toString(16)}`;
}

// A function works on full IEEE-754 doubles rather than safe integers when its
// body asks for something safe integers cannot say: a fractional or `-0`
// literal, `x / y` outside `Math.floor/ceil/trunc(x / y)`, `Math.round` or
// `Math.sign`, a `Number.is*` test, or `NaN`/`Infinity`/`Number` bit constants.
function usesDoubles(declaration, checker) {
  let trigger = null;
  const file = declaration.getSourceFile();
  const at = node => {
    const { line, character } = ts.getLineAndCharacterOfPosition(file, node.getStart());
    return ` at ${file.fileName}:${line + 1}:${character + 1}`;
  };
  const visit = node => {
    if (trigger || !node) return;
    if (ts.isNumericLiteral(node) && !Number.isSafeInteger(Number(node.text)))
      trigger = `the literal \`${node.text}\`${at(node)}`;
    else if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.MinusToken
      && ts.isNumericLiteral(unwrap(node.operand)) && Object.is(-Number(unwrap(node.operand).text), -0))
      trigger = `the \`-0\` literal${at(node)}`;
    else if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.SlashToken) {
      const parent = node.parent;
      const rounded = ts.isCallExpression(parent) && ts.isPropertyAccessExpression(unwrap(parent.expression))
        && ["floor", "ceil", "trunc"].includes(unwrap(parent.expression).name.text) && parent.arguments[0] === node;
      // `bigint / bigint` is bigint division, not binary64 arithmetic.
      if (!rounded && !(checker.getTypeAtLocation(node).flags & ts.TypeFlags.BigIntLike))
        trigger = `the division \`${node.getText(file)}\`${at(node)}`;
    } else if (ts.isCallExpression(node) && ts.isPropertyAccessExpression(unwrap(node.expression))) {
      const recv = unwrap(unwrap(node.expression).expression), fn = unwrap(node.expression).name.text;
      if (ts.isIdentifier(recv) && recv.text === "Math" && ["round", "sign"].includes(fn))
        trigger = `\`Math.${fn}\`${at(node)}`;
      // `x.toNumber()` on a `BigNumber` yields a binary64 — a function that
      // calls it works on doubles, or a fractional result is uncomputed.
      if (fn === "toNumber") try {
        if (bignumberTypeOf(ts, checker.getTypeAtLocation(recv), checker)) trigger = `the \`.toNumber()\` call${at(node)}`;
      } catch { /* the type query is advisory */ }
      if (ts.isIdentifier(recv) && recv.text === "Number" && ["isFinite", "isNaN", "isInteger", "isSafeInteger"].includes(fn))
        trigger = `\`Number.${fn}\`${at(node)}`;
    } else if (ts.isCallExpression(node) && ts.isIdentifier(unwrap(node.expression))
      && ["isNaN", "isFinite"].includes(unwrap(node.expression).text))
      trigger = `\`${unwrap(node.expression).text}\`${at(node)}`;
    else if (ts.isIdentifier(node) && (node.text === "NaN" || node.text === "Infinity"))
      trigger = `\`${node.text}\`${at(node)}`;
    else if (ts.isPropertyAccessExpression(node) && ts.isIdentifier(node.expression) && node.expression.text === "Number"
      && ["POSITIVE_INFINITY", "NEGATIVE_INFINITY", "NaN", "MAX_VALUE", "MIN_VALUE", "EPSILON"].includes(node.name.text))
      trigger = `\`Number.${node.name.text}\`${at(node)}`;
    ts.forEachChild(node, visit);
  };
  ts.forEachChild(declaration, visit);
  return trigger;
}

export class Scope {
  constructor(translator, fn) {
    this.t = translator;
    this.checker = translator.checker;
    this.fn = fn;
    this.async = Boolean(fn.modifiers?.some(m => m.kind === ts.SyntaxKind.AsyncKeyword));
    this.counter = 0;
    this.names = new Set();
    this.taken = new Set(); // Lean names used so far in this function
    const walk = (node, nested) => {
      if (ts.isIdentifier(node)) this.names.add(node.text);
      const write = writeTarget(node);
      if (write && !this.isBuiltinReceiver(node, write)) this.noteWrite(write, nested, ts.isCallExpression(node));
      ts.forEachChild(node, child => walk(child, nested ?? (ts.isFunctionLike(node) && node !== fn && !this.isForEachBody(node) ? node : null)));
    };
    this.owned = new Set();
    this.caughtExtras = new Set(); // mapper parameters that carry a promise rejection as a caught `Error`
    this.evolving = new Map(); // `let x;` variables and their types
    walk(fn, null);
    this.checkOwnership();
  }

  // `xs.forEach(x => { ... })` as a statement is a `for...of` loop in other words.
  isForEachBody(node) {
    if (!(ts.isArrowFunction(node) || ts.isFunctionExpression(node))) return false;
    const call = node.parent;
    return ts.isCallExpression(call) && ts.isExpressionStatement(call.parent) && call.arguments[0] === node
      && ts.isPropertyAccessExpression(unwrap(call.expression)) && unwrap(call.expression).name.text === "forEach"
      && node.parameters.length === 1 && this.isArray(unwrap(call.expression).expression);
  }

  // A method that merely shares a name with a mutating one, such as a call to
  // a user's own `set`, is judged as a call, not as a write.
  isBuiltinReceiver(node, write) {
    if (!ts.isCallExpression(node)) return false;
    return !this.isArray(write) && !this.isCollection(write);
  }

  isArray(node) {
    return this.checker.isArrayType(this.typeOf(node));
  }

  // The source type is decisive here, not the Lean representation: a
  // 1-tuple erases to its element and an empty tuple to `Unit`, but at runtime
  // both are still objects.
  isTupleType(type) {
    if (!type) return false;
    const bare = this.nullable(type) ? this.checker.getNonNullableType(type) : type;
    return this.checker.isTupleType(bare);
  }

  mentionsTuple(type) {
    if (!type) return false;
    if (this.checker.isTupleType(type)) return true;
    return Boolean(type.isUnion?.() && type.types.some(part => this.mentionsTuple(part)));
  }

  isString(node) { return (this.typeOf(node).flags & ts.TypeFlags.StringLike) !== 0; }

  isCollection(node) { return Boolean(this.t.collection(this.typeOf(node))); }

  // The receiver of `r.m(...)`, deciding which family the method dispatches
  // to. `T | undefined` receivers (an indexed read under
  // `noUncheckedIndexedAccess`) unwrap as `Js.unwrapPanic`: a method call on a
  // missing value throws in JS (`.panic`), unlike `!`/`as` (`Js.unwrap`,
  // `.undef`), where JavaScript carries on. A named string-literal union is a
  // Lean enumeration; its text is the generated `toJsStr`.
  receiver(node, env, lines) {
    let type = this.typeOf(node);
    const optional = this.nullable(type);
    if (optional) type = this.checker.getNonNullableType(type);
    const stored = this.storedType(node);
    const held = this.nullable(stored) ? this.checker.getNonNullableType(stored) : stored;
    let kind, enumText;
    if (held.isUnion() && held.types.every(part => part.flags & ts.TypeFlags.StringLike)) {
      const lean = this.leanOf(held, node);
      if (lean?.startsWith("_root_.")) { kind = "string"; enumText = lean; }
      else if (lean === "Js.Str") kind = "string";
    }
    kind ??= this.checker.isArrayType(type) ? "array"
      : this.t.collection(type) ? "collection"
      : type.flags & ts.TypeFlags.StringLike ? "string" : undefined;
    if (!kind) return undefined;
    // Only once the family is known: emitting the receiver (and any unwrap)
    // here and again on the generic path would duplicate its `let` bindings.
    let value = this.expression(node, env, lines);
    if (optional) value = this.bind(`Js.unwrapPanic ${value}`, lines);
    if (enumText) value = `(${enumText}.toJsStr ${value})`;
    return { kind, type, value };
  }
  dictItem(node) { return this.t.dictRecord(this.checker.getApparentType(this.typeOf(node))); }
  isDict(node) { return Boolean(this.dictItem(node)); }

  dictKey(node, env, lines) {
    if (!this.isString(node)) throw this.t.fail(node, "a record of dynamic keys is only read and written with string keys");
    return this.expression(node, env, lines);
  }

  // Writing through a name is only safe if no other name can see the value, so
  // that a value in Lean behaves like the object in JavaScript. A changed object
  // must start as a new value, and may only be read, returned or copied.
  checkOwnership() {
    for (const symbol of this.owned) {
      const declaration = symbol.valueDeclaration;
      if (!ts.isVariableDeclaration(declaration) || !declaration.initializer) {
        throw this.t.fail(declaration, `\`${symbol.name}\` is changed in place, but it may be shared with the caller`);
      }
      if (ts.isForOfStatement(declaration.parent.parent)) {
        throw this.t.fail(declaration, `\`${symbol.name}\` is an element of an array that is changed in place`);
      }
      this.requireFresh(declaration.initializer, symbol);
    }
    const walk = node => {
      if (ts.isIdentifier(node)) {
        const symbol = this.symbol(node);
        if (this.owned.has(symbol) && symbol.valueDeclaration !== node.parent) this.checkOwnedUse(node, symbol);
      }
      if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isIdentifier(unwrap(node.left))) {
        const symbol = this.symbol(unwrap(node.left));
        if (this.owned.has(symbol)) this.requireFresh(node.right, symbol);
      }
      const looped = ts.isForOfStatement(node) ? [node.expression, node.statement]
        : this.isForEachBody(node) ? [unwrap(node.parent.expression).expression, node.body] : null;
      if (looped) {
        const iterated = rootOf(looped[0]);
        if (ts.isIdentifier(iterated) && this.owned.has(this.symbol(iterated)) && this.assignedIn([looped[1]]).includes(this.symbol(iterated))) {
          throw this.t.fail(node, "changing an array while looping over it is not supported");
        }
      }
      ts.forEachChild(node, walk);
    };
    walk(this.fn);
  }

  requireFresh(node, symbol) {
    node = unwrap(node);
    const fresh = ts.isArrayLiteralExpression(node) || ts.isObjectLiteralExpression(node)
      || (ts.isNewExpression(node) && this.isCollection(node))
      || (ts.isCallExpression(node) && ts.isPropertyAccessExpression(unwrap(node.expression))
        && ["slice", "map", "filter", "concat"].includes(unwrap(node.expression).name.text) && this.isArray(unwrap(node.expression).expression));
    if (!fresh) throw this.t.fail(node, `\`${symbol.name}\` is changed in place, so it must start as a new array or object`);
  }

  checkOwnedUse(node, symbol) {
    const parent = node.parent;
    const read = (ts.isPropertyAccessExpression(parent) && parent.expression === node)
      || (ts.isElementAccessExpression(parent) && parent.expression === node)
      || (ts.isElementAccessExpression(parent) && parent.argumentExpression === node)
      || (ts.isForOfStatement(parent) && parent.expression === node)
      || ts.isReturnStatement(parent) || ts.isSpreadElement(parent)
      || (ts.isBinaryExpression(parent) && parent.left === node && ts.isAssignmentOperator(parent.operatorToken.kind))
      || (ts.isBinaryExpression(parent) && parent.right === node && parent.operatorToken.kind === ts.SyntaxKind.InKeyword && this.isDict(node))
      || (ts.isCallExpression(parent) && parent.arguments[0] === node && this.isDict(node) && ts.isPropertyAccessExpression(unwrap(parent.expression))
        && ts.isIdentifier(unwrap(parent.expression).expression) && unwrap(parent.expression).expression.text === "Object"
        && (unwrap(parent.expression).name.text === "keys"
          || (unwrap(parent.expression).name.text === "values" && !(this.dictItem(node).flags & ts.TypeFlags.Object))));
    if (read) return;
    // Primitive values aren't shared, so reading them is always fine.
    if (!(this.typeOf(node).flags & ts.TypeFlags.Object)) return;
    throw this.t.fail(node, `\`${symbol.name}\` is changed in place, so it can't be passed around or stored here`);
  }

  noteWrite(target, nested, method) {
    target = unwrap(target);
    if (ts.isObjectLiteralExpression(target) || ts.isArrayLiteralExpression(target)) {
      const parts = assignmentParts(target);
      for (const binding of parts.bindings) this.noteWrite(binding, nested, false);
      for (const mutation of parts.mutations) this.noteWrite(mutation, nested, false);
      return;
    }
    const root = rootOf(target);
    if (nested) {
      const call = nested.parent;
      const callback = ts.isCallExpression(call) && ts.isPropertyAccessExpression(unwrap(call.expression)) ? unwrap(call.expression).name.text : undefined;
      if (callback === "every" || callback === "some") {
        throw this.t.fail(target, "assignment inside an array callback is not supported yet");
      }
      throw this.t.fail(target, "assignment inside a nested function is not supported yet");
    }
    if (!ts.isIdentifier(root)) throw this.t.fail(target, "this write is not supported yet");
    const symbol = this.symbol(root);
    const declaration = symbol?.valueDeclaration;
    if (!declaration || this.isModuleLevel(declaration)) throw this.t.fail(target, "assignment to module-level state");
    if (method && !ts.isIdentifier(target)) throw this.t.fail(target, "changing a nested array is not supported yet");
    if (root !== target || method) {
      if ((ts.isPropertyAccessExpression(target) || ts.isElementAccessExpression(target))
          && this.checker.isTupleType(this.typeOf(unwrap(target.expression)))) {
        throw this.t.fail(target, "mutation of a fixed tuple is not supported");
      }
      if (ts.isPropertyAccessExpression(target) && !ts.isIdentifier(unwrap(target.expression))) throw this.t.fail(target, "writing to a nested field is not supported yet");
      if (ts.isElementAccessExpression(target) && !ts.isIdentifier(unwrap(target.expression))) throw this.t.fail(target, "writing to a nested element is not supported yet");
      this.owned.add(symbol);
    }
  }

  // A parameter, as Lean sees it. A default or a destructuring pattern is applied
  // at the top of the function, in `prologue`.
  parameter(p, index, prologue, env) {
    if (p.dotDotDotToken) throw this.t.fail(p, "rest parameters are not supported yet");
    const declared = this.checker.getTypeAtLocation(p);
    const collapsible = !p.initializer && p.questionToken && hasNullAndUndefined(declared);
    const type = p.initializer || collapsible ? this.withoutUndefined(declared) : declared;
    if (ts.isIdentifier(p.name)) {
      const symbol = this.symbol(p.name);
      local(p.name.text);
      if (declared.flags & ts.TypeFlags.Unknown) {
        if (p.initializer || p.questionToken) throw this.t.fail(p, "an optional or defaulted `unknown` parameter is not supported yet");
        this.t.unknownParams.add(symbol);
        this.taken.add(this.rebind(symbol, env));
        return `(${this.current(symbol, env)} : Js.Unknown)`;
      }
      if (!p.initializer) {
        this.taken.add(this.rebind(symbol, env));
        return `(${this.current(symbol, env)} : ${this.t.type(type, p)})`;
      }
      if (!type) throw this.t.fail(p, "a defaulted parameter whose type is only `undefined` is not supported");
      const argument = `${p.name.text}_arg`;
      this.taken.add(argument);
      const inner = [];
      const fallback = this.convert(p.initializer, type, env, inner);
      prologue.push(`let ${this.rebind(symbol, env)} ← match ${argument} with`, "  | some value => Result.ok value",
        "  | none => do", ...inner.map(l => `    ${l}`), `    Result.ok ${fallback}`);
      return `(${argument} : (Option ${this.t.type(type, p)}))`;
    }
    if (ts.isArrayBindingPattern(p.name) && !p.initializer) {
      if (!this.checker.isTupleType(type)) throw this.t.fail(p, "array destructuring is only supported on fixed-length tuples");
      const argument = `arg${index}`;
      this.taken.add(argument);
      this.tupleBindings(p.name, argument, type, env, prologue);
      return `(${argument} : ${this.t.type(type, p)})`;
    }
    if (!ts.isObjectBindingPattern(p.name) || p.initializer) throw this.t.fail(p, "this parameter shape is not supported yet");
    this.refuseHandle(p, p);
    this.leanOf(type, p); // declares the type, and with it which of its fields are cut
    for (const element of p.name.elements) {
      if (ts.isIdentifier(element.name)) this.refuseCut(element, p, element.propertyName?.getText() ?? element.name.text);
    }
    const argument = `arg${index}`;
    this.taken.add(argument);
    for (const element of p.name.elements) {
      if (element.dotDotDotToken || element.initializer || !ts.isIdentifier(element.name)) throw this.t.fail(element, "only plain destructuring is supported for now");
      const field = element.propertyName?.getText() ?? element.name.text;
      prologue.push(`let ${this.rebind(this.symbol(element.name), env)} ← Result.ok (${argument}.${name(field)})`);
    }
    return `(${argument} : ${this.t.type(type, p)})`;
  }

  functionFlow(returns, result) {
    const isVoid = result === "Unit";
    return {
      returns, result,
      fall: () => {
        if (!isVoid) throw this.t.fail(this.fn, "a path reaches the end of the function without `return`");
        return ["Result.ok ()"];
      },
      ret: value => [`Result.ok ${value}`],
    };
  }

  // A path that ends by joining the code after a branch. Only `vars` change.
  joinFlow(vars, outer) {
    return {
      returns: outer.returns, result: outer.result,
      fall: env => [`Result.ok ${this.tuple(vars, env)}`],
      ret: null,
    };
  }

  // Aeneas's `do` can't elaborate a name rebound in a nested block, so nothing
  // is ever shadowed: each assignment makes a new name, and `env` tracks which
  // name is current for a variable on this path.
  current(symbol, env) {
    if (env.get(symbol)?.unassigned) throw this.t.fail(symbol.valueDeclaration, `\`${symbol.name}\` is not assigned on every path before it is used`);
    return env.get(symbol)?.lean ?? local(symbol.name);
  }

  rebind(symbol, env, extra = {}) {
    const base = local(symbol.name);
    let lean = base;
    for (let version = 1; this.taken.has(lean) || (lean !== base && this.names.has(lean)); version += 1) {
      lean = base.startsWith("«") ? `${symbol.name}_v${version}` : `${base}_${version}`;
    }
    this.taken.add(lean);
    // What was learned about its fields no longer holds.
    for (const key of [...env.keys()]) {
      if (typeof key === "string" && (key.startsWith(`field:${symbol.name}.`))) env.delete(key);
    }
    const { tag, bound } = env.get(symbol) ?? {};
    env.set(symbol, { tag, bound, ...extra, lean });
    return lean;
  }

  tuple(vars, env) {
    if (!vars.length) return "()";
    const names = vars.map(v => this.current(v, env));
    return names.length === 1 ? names[0] : `(${names.join(", ")})`;
  }

  // Binds `vars` to new names in `env`, for the code after a join.
  pattern(vars, env) {
    if (!vars.length) return "_";
    const names = vars.map(v => this.rebind(v, env));
    return names.length === 1 ? names[0] : `(${names.join(", ")})`;
  }

  tupleType(vars, node) {
    if (!vars.length) return "Unit";
    return vars.map(v => v.leanType ?? this.t.type(this.declaredType(v, node), node)).join(" × ");
  }

  // Variables declared outside `nodes` and written inside them, in a stable order.
  assignedIn(nodes, declaredInside = () => false) {
    const found = new Map();
    const walk = node => {
      if (ts.isFunctionLike(node) && !this.isForEachBody(node)) return;
      const write = writeTarget(node);
      if (write && !this.isBuiltinReceiver(node, write)) {
        const symbol = this.symbol(rootOf(write));
        if (symbol && !this.isWithin(symbol, nodes) && !declaredInside(symbol)) found.set(symbol.name, symbol);
      }
      ts.forEachChild(node, walk);
    };
    nodes.filter(Boolean).forEach(walk);
    return [...found.keys()].sort().map(key => found.get(key));
  }

  isWithin(symbol, nodes) {
    const declaration = symbol.valueDeclaration;
    return nodes.some(node => node && declaration.pos >= node.pos && declaration.end <= node.end
      && declaration.getSourceFile() === node.getSourceFile());
  }

  // Does this contain a `return`, `break` or `continue` that leaves it?
  jumps(node) {
    if (!node) return false;
    let found = false;
    const walk = (current, loop, breakable) => {
      if (found || ts.isFunctionLike(current)) return;
      if (ts.isReturnStatement(current)) found = true;
      else if (ts.isBreakStatement(current) && !breakable) found = true;
      else if (ts.isContinueStatement(current) && !loop) found = true;
      else {
        const inLoop = loop || ts.isIterationStatement(current, false);
        const inBreakable = breakable || ts.isIterationStatement(current, false) || ts.isSwitchStatement(current);
        ts.forEachChild(current, child => walk(child, inLoop, inBreakable));
      }
    };
    walk(node, false, false);
    return found;
  }

  fresh() {
    let candidate;
    do { candidate = `tmp${++this.counter}`; } while (this.names.has(candidate));
    return candidate;
  }

  symbol(node) {
    // In `{ a }`, the name is both a property and a read of the variable `a`.
    const symbol = node.parent && ts.isShorthandPropertyAssignment(node.parent)
      ? this.checker.getShorthandAssignmentValueSymbol(node.parent)
      : this.checker.getSymbolAtLocation(node);
    return symbol && symbol.flags & ts.SymbolFlags.Alias ? this.checker.getAliasedSymbol(symbol) : symbol;
  }

  typeOf(node) {
    // `e.message` and `e.name` of a caught `e` are strings, even when `e` was written `: any`.
    if (ts.isPropertyAccessExpression(node) && (node.name.text === "message" || node.name.text === "name") && this.caughtVariable(node.expression)) return this.checker.getStringType?.() ?? this.checker.getTypeAtLocation(node);
    return this.checker.getTypeAtLocation(node);
  }

  // The `catch (e)` variable a node stands for, through parentheses and `as Error`.
  caughtVariable(node) {
    for (;;) {
      node = unwrap(node);
      if (ts.isAsExpression(node) && ts.isTypeReferenceNode(node.type) && ts.isIdentifier(node.type.typeName) && node.type.typeName.text === "Error" && !node.type.typeArguments) { node = node.expression; continue; }
      break;
    }
    if (!ts.isIdentifier(node)) return undefined;
    const symbol = this.symbol(node);
    if (this.caughtExtras.has(symbol)) return node;
    const declaration = symbol?.valueDeclaration;
    return declaration && ts.isVariableDeclaration(declaration) && ts.isCatchClause(declaration.parent) ? node : undefined;
  }

  isNumber(node) {
    const type = this.typeOf(node);
    return (type.flags & ts.TypeFlags.NumberLike) !== 0 || (type.isUnion() && type.types.every(t => t.flags & ts.TypeFlags.NumberLike));
  }
  // A string, or an unnamed union of strings, which `type` also calls `Js.Str`.
  isText(node) {
    const type = this.typeOf(node);
    return this.isString(node) || (type.isUnion() && !type.aliasSymbol && type.types.every(t => t.flags & ts.TypeFlags.StringLike));
  }
  // The Lean type of `type`, when it has one.
  leanOf(type, node) {
    try {
      return this.t.type(type, node);
    } catch (error) {
      if (error instanceof Unsupported) return undefined;
      throw error;
    }
  }
  withoutUndefined(type) {
    return withoutUndefined(this.checker, type);
  }

  // Which nullish values a type allows.
  nothing(type) {
    const kinds = type.isUnion() ? type.types.filter(t => t.flags & (ts.TypeFlags.Null | ts.TypeFlags.Undefined)) : [];
    if (kinds.length > 1) return "both";
    return kinds[0]?.flags & ts.TypeFlags.Null ? "null" : kinds.length ? "undefined" : undefined;
  }
  isBoolean(node) { return (this.typeOf(node).flags & ts.TypeFlags.BooleanLike) !== 0; }
  isBigInt(node) {
    const type = this.typeOf(node);
    return (type.flags & ts.TypeFlags.BigIntLike) !== 0 || (type.isUnion() && type.types.every(t => t.flags & ts.TypeFlags.BigIntLike));
  }
  isUndefined(node) {
    return ts.isIdentifier(node) && node.text === "undefined" && !this.symbol(node)?.valueDeclaration;
  }

  isNull(node) {
    node = unwrap(node);
    return node.kind === ts.SyntaxKind.NullKeyword || this.isUndefined(node);
  }

  typeHasUndefined(type) {
    return Boolean(type.flags & ts.TypeFlags.Undefined)
      || (type.isUnion() && type.types.some(t => t.flags & ts.TypeFlags.Undefined));
  }

  // `typeof x === "undefined"` (or `!==`), where `x` is an identifier.
  typeofUndefinedTest(node) {
    node = unwrap(node);
    if (!ts.isBinaryExpression(node)) return undefined;
    const op = node.operatorToken.kind;
    if (op !== ts.SyntaxKind.EqualsEqualsEqualsToken && op !== ts.SyntaxKind.ExclamationEqualsEqualsToken) return undefined;
    const left = unwrap(node.left), right = unwrap(node.right);
    const typeOf = ts.isTypeOfExpression(left) ? left : ts.isTypeOfExpression(right) ? right : undefined;
    const literal = typeOf === left ? right : left;
    if (!typeOf || !ts.isStringLiteralLike(literal) || literal.text !== "undefined") return undefined;
    const subject = unwrap(typeOf.expression);
    if (!ts.isIdentifier(subject)) return undefined;
    return { subject, equal: op === ts.SyntaxKind.EqualsEqualsEqualsToken };
  }

  checkTypeofUndefined(test, node) {
    const symbol = this.symbol(test.subject);
    const declaration = symbol?.valueDeclaration;
    if (!declaration || this.isModuleLevel(declaration) || this.t.program.isSourceFileDefaultLibrary(declaration.getSourceFile())) {
      throw this.t.fail(node, `\`typeof x === "undefined"\` is only supported on a parameter or local variable`);
    }
    const type = this.typeOf(test.subject);
    if (!this.typeHasUndefined(type)) {
      throw this.t.fail(node, `\`typeof x === "undefined"\` is only supported where \`x\`'s type includes \`undefined\``);
    }
    if (this.nothing(type) === "both") {
      throw this.t.fail(node, `\`typeof x === "undefined"\` can't tell \`null\` from \`undefined\` here; use a type with one nullish value`);
    }
  }

  // The declared type of a variable, ignoring narrowing.
  declaredType(symbol, node) {
    if (this.evolving.has(symbol)) return this.evolving.get(symbol);
    return this.checker.getTypeOfSymbolAtLocation(symbol, symbol.valueDeclaration ?? node);
  }

  // The type a variable or field is stored as. An earlier test can narrow an
  // enumeration to one member, and TypeScript then reports a plain literal.
  storedType(node) {
    if (ts.isIdentifier(node)) {
      const symbol = this.symbol(node);
      if (symbol?.valueDeclaration) return this.declaredType(symbol, node);
    }
    if (ts.isPropertyAccessExpression(node)) {
      const field = this.typeOf(node.expression).getProperty(node.name.text);
      if (field) return this.checker.getTypeOfSymbol(field);
    }
    return this.typeOf(node);
  }

  // ------------------------------------------------------------ statements

  // Lines for `statements`, followed by whatever `flow` does at the end. Local
  // bindings are written `let x ← Result.ok v`: Aeneas's `do` can't elaborate a
  // plain `let` inside a loop body, and `step*` removes these for free.
  block(statements, flow, env) {
    if (!statements.length) return flow.fall(env);
    const mark = this.t.sourceMark(statements[0]);
    const lines = this.blockEmission(statements, flow, env);
    return mark ? [mark, ...lines] : lines;
  }

  blockEmission(statements, flow, env) {
    const [first, ...rest] = statements;
    if (ts.isBlock(first)) {
      // Inner declarations go out of scope, which Lean's shadowing can't express
      // once code follows the block, so a block with declarations must join.
      const declares = first.statements.some(ts.isVariableStatement);
      if (declares && rest.length && !this.exits(first)) return this.joined(first, rest, flow, env);
      return this.block([...first.statements, ...rest], flow, env);
    }
    if (ts.isEmptyStatement(first)) return this.block(rest, flow, env);
    if (ts.isReturnStatement(first)) {
      if (!flow.ret) throw this.t.fail(first, "`return` here is not supported yet");
      if (flow.discard) {
        const lines = [];
        if (first.expression) this.expression(first.expression, env, lines);
        return [...lines, ...flow.ret("()", env)];
      }
      if (!first.expression) {
        if (flow.result !== "Unit") throw this.t.fail(first, "`return` without a value");
        return flow.ret("()", env);
      }
      return this.returning(first.expression, flow, env);
    }
    if (ts.isThrowStatement(first)) return this.throwing(first, env);
    if (ts.isBreakStatement(first) || ts.isContinueStatement(first)) {
      if (first.label) throw this.t.fail(first, "labels are not supported");
      const leave = ts.isBreakStatement(first) ? flow.brk : flow.cont;
      if (!leave) throw this.t.fail(first, "this `break` or `continue` is not supported yet");
      return leave(env);
    }
    if (ts.isVariableStatement(first)) return this.variable(first, rest, flow, env);
    if (ts.isExpressionStatement(first) && ts.isCallExpression(unwrap(first.expression))
      && unwrap(first.expression).arguments[0] && this.isForEachBody(unwrap(unwrap(first.expression).arguments[0]))) {
      return this.forEach(first, unwrap(first.expression), rest, flow, env);
    }
    if (ts.isExpressionStatement(first)) return this.effect(first, rest, flow, env);
    if (ts.isIfStatement(first)) return this.conditional(first, rest, flow, env);
    if (ts.isSwitchStatement(first)) return this.switching(first, rest, flow, env);
    if (ts.isTryStatement(first)) return this.attempt(first, rest, flow, env);
    if (ts.isForOfStatement(first)) return this.forOf(first, rest, flow, env);
    if (ts.isForStatement(first)) return this.forLoop(first, rest, flow, env);
    if (ts.isWhileStatement(first)) return this.whileLoop(first, rest, flow, env);
    throw this.t.fail(first, `\`${ts.SyntaxKind[first.kind]}\` is not supported yet`);
  }

  // Runs `node` as its own sequence, then continues with `rest`.
  joined(node, rest, flow, env) {
    if (this.jumps(node)) throw this.t.fail(node, "a nested block that returns is not supported yet");
    const vars = this.assignedIn([node]);
    const inner = this.block([...node.statements], this.joinFlow(vars, flow), new Map(env));
    const after = new Map(env);
    return [`let ${this.pattern(vars, after)} ← do`, ...this.indent(inner), ...this.block(rest, flow, after)];
  }

  returning(node, flow, env) {
    const lines = [];
    // `return <eff>` in Effect code is the effect itself as the tail, not a fulfilled value.
    // `eff` first: its sub-expressions push their `let` binds into `lines`.
    if (this.effMode && this.t.effectOf(this.typeOf(node), node)) { const term = this.eff(node, env, lines); return [...lines, term]; }
    // `return yield* e`: `e` runs, its result is returned (a `yield* fail` yields `never`,
    // so the bind is dead code — as it should be).
    if (this.effMode && ts.isYieldExpression(node)) {
      const value = this.yielding(node, env, lines);
      return [...lines, ...flow.ret(value, env)];
    }
    const value = this.convert(node, flow.returns, env, lines);
    return [...lines, ...flow.ret(value, env)];
  }

  // A thrown value stops the function with `.panic` (as a built-in's RangeError does),
  // which is how `try` tells a thrown exception from leaving the model (`.undef`). An
  // Effect defect (`Js.Eff.die`) has its own code, `.assertionFailure`.
  throwing(statement, env) {
    // A `throw` in Effect code is a defect: not an outcome the model can name. The one
    // exception is the `try` part of `Effect.try`, where it is the value `catch` maps.
    if (this.effMode && !this.thunkReject) {
      // A `throw yield* e` runs `e` first: a typed failure there propagates as the
      // generator's own failure, so `e`'s Effect comes before the defect.
      const lines = [];
      const thrown = unwrap(statement.expression);
      if (ts.isYieldExpression(thrown)) this.yielding(thrown, env, lines);
      return [...lines, ...(this.catchable ? this.rejecting(statement, env) : ["Js.Eff.die"])];
    }
    if (this.async) return this.rejecting(statement, env);
    const thrown = unwrap(statement.expression);
    // The thrown value isn't part of the model — a throw is `.panic` whatever
    // it carries. What the `new` expression's arguments compute doesn't have to
    // be translated: a call or a template there still ends in one thrown
    // exception, and any failure inside it is an exception in JavaScript too.
    // A write inside them can't be skipped the same way — `xs.push(1)` in the
    // message still changes `xs` for the `catch` in JavaScript.
    if (!ts.isNewExpression(thrown)) throw this.t.fail(statement, "only `throw new SomeError(...)` is supported for now");
    if (!this.errorConstructor(thrown)) {
      throw this.t.fail(thrown, "only a built-in error class, or a subclass whose constructor only initializes the error instance, can be thrown");
    }
    // A subclass's whole construction path has already been checked by the
    // positive grammar in `errorConstructor`. Built-in errors keep the older,
    // wider argument scan for the data-shaped arguments they merely store.
    if (this.builtinError(unwrap(thrown.expression))) {
      const bad = this.scanThrownArg(thrown);
      if (bad) throw this.t.fail(bad.node, `a ${bad.kind} inside a thrown error's arguments is not supported yet`);
    }
    return ["Result.fail .panic"];
  }

  // The identifier names a built-in error class only when it resolves to a
  // TypeScript lib declaration — a local `class RangeError` or an imported
  // `Error` lookalike goes through the user-class check instead.
  builtinError(node) {
    const name = ts.isIdentifier(node) ? node.text
      : ts.isPropertyAccessExpression(node) && ts.isIdentifier(node.expression)
        && node.expression.text === "globalThis" ? node.name.text : undefined;
    if (!name || !/^(Aggregate|Range|Type|Syntax|Reference|URI|Eval)?Error$/.test(name)) return false;
    const declaration = this.symbol(node)?.valueDeclaration;
    return Boolean(declaration) && this.t.program.isSourceFileDefaultLibrary(declaration.getSourceFile());
  }

  errorParentDeclaration(expression) {
    const node = unwrap(expression);
    const declaration = ts.isIdentifier(node) ? this.symbol(node)?.valueDeclaration : undefined;
    return declaration && ts.isClassDeclaration(declaration) ? declaration : undefined;
  }

  hasDecorator(node) {
    let found = false;
    const walk = current => {
      if (found) return;
      if ((ts.getDecorators(current)?.length ?? 0) > 0) { found = true; return; }
      ts.forEachChild(current, walk);
    };
    walk(node);
    return found;
  }

  // Whether assigning `this.<property>` reaches an accessor through the
  // prototype chain instead of initializing data on the fresh object. The
  // object itself is invisible in synchronous code, where a thrown value is
  // `.panic` and a catch can't read it; a setter is user code the model
  // doesn't see, and a getter-only accessor makes the write throw instead.
  errorHasAccessor(declaration, property, seen = new Set()) {
    if (property === "__proto__") return true;
    if (seen.has(declaration)) return true;
    seen.add(declaration);
    const named = member => {
      if (!member.name || ts.isComputedPropertyName(member.name)) return true;
      return member.name.text === property;
    };
    const instanceMember = member => !member.modifiers?.some(modifier => modifier.kind === ts.SyntaxKind.StaticKeyword);
    if (declaration.members.some(member => (ts.isSetAccessorDeclaration(member) || ts.isGetAccessorDeclaration(member))
      && instanceMember(member) && named(member))) return true;
    for (const parent of declaration.heritageClauses
      ?.filter(clause => clause.token === ts.SyntaxKind.ExtendsKeyword)
      .flatMap(clause => [...clause.types]) ?? []) {
      if (this.builtinError(unwrap(parent.expression))) continue;
      const parentDeclaration = this.errorParentDeclaration(parent.expression);
      if (!parentDeclaration || this.errorHasAccessor(parentDeclaration, property, seen)) return true;
    }
    return false;
  }

  // `this.x = value` in a thrown error's constructor. The value is primitive
  // and pure, and no accessor answers it, so the write only initializes the fresh
  // object whose contents synchronous code never observes.
  ownErrorWrite(statement, instance, pure) {
    if (!ts.isExpressionStatement(statement)) return false;
    const write = unwrap(statement.expression);
    if (!ts.isBinaryExpression(write) || write.operatorToken.kind !== ts.SyntaxKind.EqualsToken) return false;
    const left = unwrap(write.left);
    if (!ts.isPropertyAccessExpression(left) || unwrap(left.expression).kind !== ts.SyntaxKind.ThisKeyword) return false;
    return !this.errorHasAccessor(instance, left.name.text) && pure(write.right);
  }

  // A constructor parameter property (`constructor(public x: string)`) writes
  // `this.x` after `super(...)`, so it is an initialization on the same terms.
  ownParameterWrite(param, instance) {
    const property = param.modifiers?.some(modifier => [
      ts.SyntaxKind.PublicKeyword, ts.SyntaxKind.PrivateKeyword, ts.SyntaxKind.ProtectedKeyword, ts.SyntaxKind.ReadonlyKeyword,
    ].includes(modifier.kind));
    if (!property) return true;
    return ts.isIdentifier(param.name) && !this.errorHasAccessor(instance, param.name.text);
  }

  unasserted(node) {
    for (;;) {
      node = unwrap(node);
      if (ts.isAsExpression(node) || ts.isSatisfiesExpression(node) || ts.isTypeAssertionExpression(node) || ts.isNonNullExpression(node)) {
        node = node.expression;
        continue;
      }
      return node;
    }
  }

  scanTypeOf(node) {
    return this.typeOf(this.unasserted(node));
  }

  // `Object.setPrototypeOf(this, C.prototype)` — the downlevel-class fix — is
  // another write only to the fresh object when `C` is the class being built.
  ownPrototypeReset(statement, declaration) {
    if (!ts.isExpressionStatement(statement)) return false;
    const call = unwrap(statement.expression);
    if (!ts.isCallExpression(call) || call.arguments.length !== 2) return false;
    const callee = unwrap(call.expression);
    if (!ts.isPropertyAccessExpression(callee) || callee.name.text !== "setPrototypeOf"
      || !ts.isIdentifier(callee.expression) || callee.expression.text !== "Object" || this.isLocal(callee.expression)) return false;
    if (unwrap(call.arguments[0]).kind !== ts.SyntaxKind.ThisKeyword) return false;
    const prototype = unwrap(call.arguments[1]);
    if (!ts.isPropertyAccessExpression(prototype) || prototype.name.text !== "prototype") return false;
    const owner = unwrap(prototype.expression);
    return ts.isIdentifier(owner) && this.symbol(owner)?.valueDeclaration === declaration;
  }

  // Whether a primitive-valued identifier in error initialization is bound in
  // a way this check can prove: a simple parameter, or a simple `const` whose
  // initializer passes the same positive grammar. Following the initializer is
  // what keeps an assertion inside it from laundering an object into a primitive
  // type. Imported constants resolve to their original declaration through
  // `symbol`, so the SDK's shared numeric constants are covered too.
  errorPrimitiveBinding(node, constants) {
    if (this.isUndefined(node)) return true;
    const symbol = this.symbol(node);
    const declaration = symbol?.valueDeclaration ?? symbol?.declarations?.[0];
    if (!symbol || !declaration) return false;
    const type = this.checker.getTypeOfSymbolAtLocation(symbol, node);
    if (!this.isPrimitiveType(type)) return false;
    if (declaration.kind === ts.SyntaxKind.Parameter) return ts.isIdentifier(declaration.name);
    if (!ts.isVariableDeclaration(declaration) || !ts.isIdentifier(declaration.name)) return false;
    if (!(ts.getCombinedNodeFlags(declaration) & ts.NodeFlags.Const) || !declaration.initializer) return false;
    // A provisional false rejects cycles. Cache the completed result so a
    // shared initializer is checked only once per constructor.
    if (constants.has(symbol)) return constants.get(symbol);
    constants.set(symbol, false);
    this.t.checkFile(declaration.getSourceFile());
    this.t.checkDeclaration(declaration);
    const safe = !this.errorExpressionProblem(declaration.initializer, constants);
    constants.set(symbol, safe);
    return safe;
  }

  // The only call in the positive initialization grammar: an unshadowed global
  // primitive conversion. With recursively primitive inputs these are specified
  // built-ins, not user code. In particular `BigInt(number)` stays available in
  // safe-integer mode, while object inputs remain outside the grammar altogether.
  errorConversionCall(node) {
    if (node.questionDotToken) return false;
    const callee = unwrap(node.expression);
    return ts.isIdentifier(callee)
      && ["String", "Number", "Boolean", "BigInt", "Symbol"].includes(callee.text)
      && !this.isLocal(callee);
  }

  // Positive grammar for evaluation on the error-construction path. Every
  // production both evaluates without user code and yields a primitive:
  // literals; well-bound primitive parameters/constants; primitive templates;
  // primitive arithmetic, comparison, boolean and conditional composition;
  // assertions only when their operand independently passes the same grammar;
  // and unshadowed primitive conversions. Property/element reads, spreads,
  // writes, tagged templates, object evaluation tricks such as `in` and
  // `instanceof`, arbitrary calls and nested constructor objects are outside
  // the grammar. Returns the first problem, or null when the expression passes.
  errorExpressionProblem(node, constants) {
    node = unwrap(node);
    if (writeTarget(node)) return { kind: "write", node };
    if (ts.isStringLiteral(node) || ts.isNoSubstitutionTemplateLiteral(node) || ts.isNumericLiteral(node)
      || ts.isBigIntLiteral(node) || [ts.SyntaxKind.TrueKeyword, ts.SyntaxKind.FalseKeyword, ts.SyntaxKind.NullKeyword].includes(node.kind)) {
      return null;
    }
    const each = nodes => {
      for (const child of nodes) {
        const bad = this.errorExpressionProblem(child, constants);
        if (bad) return bad;
      }
      return null;
    };
    if (ts.isIdentifier(node)) {
      return this.errorPrimitiveBinding(node, constants) ? null : { kind: "non-primitive value", node };
    }
    if (ts.isTemplateExpression(node)) return each(node.templateSpans.map(span => span.expression));
    if (ts.isAsExpression(node) || ts.isSatisfiesExpression(node) || ts.isTypeAssertionExpression(node) || ts.isNonNullExpression(node)) {
      return this.errorExpressionProblem(node.expression, constants);
    }
    if (ts.isConditionalExpression(node)) return each([node.condition, node.whenTrue, node.whenFalse]);
    if (ts.isPrefixUnaryExpression(node)
      && [ts.SyntaxKind.PlusToken, ts.SyntaxKind.MinusToken, ts.SyntaxKind.TildeToken,
        ts.SyntaxKind.ExclamationToken, ts.SyntaxKind.TypeOfKeyword].includes(node.operator)) {
      return this.errorExpressionProblem(node.operand, constants);
    }
    if (ts.isBinaryExpression(node)) {
      if (!ERROR_INIT_OPERATORS.has(node.operatorToken.kind)) return { kind: "non-primitive value", node };
      return each([node.left, node.right]);
    }
    if (ts.isCallExpression(node)) {
      if (!this.errorConversionCall(node)) return { kind: "call", node };
      return each(node.arguments ?? []);
    }
    // Even an inert nested constructor produces an object, outside this primitive
    // grammar, and proving it inert is unnecessary for the SDK pattern.
    if (ts.isNewExpression(node)) return { kind: "call", node };
    return { kind: "non-primitive value", node };
  }

  // The callee of a `new` expression is an error class that runs no code the
  // model can't see: a built-in error, or a subclass whose source-visible
  // `extends` heritage is itself one of these. The whole construction path is
  // positive-checked: arguments at the `new` site, constructor parameter
  // defaults and parameter properties, `super(...)` arguments, writes to the
  // fresh instance, field initializers, and the inherited constructors and
  // initializers they reach. `seen` is defensive against heritage cycles.
  errorConstructor(node, seen = new Set(), instance = undefined) {
    const callee = unwrap(node.expression);
    if (this.builtinError(callee)) return true;
    const declaration = ts.isIdentifier(callee) ? this.symbol(callee)?.valueDeclaration : undefined;
    if (!declaration || !ts.isClassDeclaration(declaration) || seen.has(declaration)) return false;
    // An ambient or outside declaration says what the class claims, not what its
    // constructor or prototype does at runtime.
    if (declaration.modifiers?.some(modifier => modifier.kind === ts.SyntaxKind.DeclareKeyword)) return false;
    if (this.hasDecorator(declaration)) return false;
    this.t.checkFile(declaration.getSourceFile());
    this.t.checkDeclaration(declaration);
    const constructed = instance ?? declaration;
    const checking = new Set(seen).add(declaration);
    const constants = new Map();
    const pure = arg => !arg || !this.errorExpressionProblem(arg, constants);
    const argumentsOk = (node.arguments ?? []).every(pure);
    const heritage = declaration.heritageClauses
      ?.filter(clause => clause.token === ts.SyntaxKind.ExtendsKeyword)
      .flatMap(clause => [...clause.types]) ?? [];
    const parentOk = heritage.every(parent =>
      this.builtinError(unwrap(parent.expression))
      || (ts.isIdentifier(unwrap(parent.expression))
        && this.errorConstructor({ expression: parent.expression }, checking, constructed)));
    return argumentsOk && parentOk && declaration.members.every(member => {
      if (ts.isConstructorDeclaration(member)) {
        return member.parameters.every(param => ts.isIdentifier(param.name) && pure(param.initializer) && this.ownParameterWrite(param, constructed))
          && (member.body?.statements ?? []).every(statement => {
            const call = ts.isExpressionStatement(statement) && ts.isCallExpression(statement.expression)
              && statement.expression.expression.kind === ts.SyntaxKind.SuperKeyword ? statement.expression : null;
            return Boolean(call) && call.arguments.every(pure)
              || this.ownErrorWrite(statement, constructed, pure)
              || this.ownPrototypeReset(statement, declaration);
          });
      }
      // A computed member name is evaluated when the class is defined. That
      // expression is outside the constructor initialization the model checks.
      if ((ts.isPropertyDeclaration(member) || ts.isMethodDeclaration(member)
        || ts.isGetAccessorDeclaration(member) || ts.isSetAccessorDeclaration(member))
        && member.name && ts.isComputedPropertyName(member.name)) return false;
      if (ts.isPropertyDeclaration(member)) return !member.initializer || pure(member.initializer);
      // A static block runs at class definition; methods and accessors don't
      // run on construction. An instance accessor can run or throw through
      // `this.x = ...`, which `ownErrorWrite` rejects by looking for it.
      return !ts.isClassStaticBlockDeclaration(member);
    });
  }

  // A string, number, boolean or bigint — or a union of those plus
  // null/undefined: a value JavaScript can coerce without running user code.
  isPrimitiveType(type) {
    return Boolean(type.flags
      & (ts.TypeFlags.StringLike | ts.TypeFlags.NumberLike | ts.TypeFlags.BooleanLike | ts.TypeFlags.BigIntLike
        | ts.TypeFlags.ESSymbolLike | ts.TypeFlags.Undefined | ts.TypeFlags.Null))
      || (type.isUnion() && type.types.every(member => this.isPrimitiveType(member)));
  }

  // An object/array literal whose members are data only — a getter, method or
  // spread inside it can run `get`, `Symbol.iterator` or `next` when the
  // constructor reads the member.
  dataLiteral(node) {
    if (ts.isObjectLiteralExpression(node)) return node.properties.every(member =>
      ts.isPropertyAssignment(member) || ts.isShorthandPropertyAssignment(member));
    if (ts.isArrayLiteralExpression(node)) return node.elements.every(element =>
      !ts.isSpreadElement(element) || this.dataLiteral(element.expression));
    return false;
  }

  // Expression positions inside a thrown error's arguments where JavaScript
  // coerces to a primitive — running `toString`, `valueOf` or
  // `Symbol.toPrimitive` when the operand is an object. `new`/call arguments
  // aren't here: a `new Error` argument is typed `string` (an object there is
  // a compile error anyway), and options like `{cause}` or an error list are
  // stored, not coerced. `o == null` checks nullishness, not the object.
  coerces(node) {
    if (ts.isTemplateSpan(node)) return [node.expression];
    if (ts.isPrefixUnaryExpression(node)
      && (node.operator === ts.SyntaxKind.PlusToken || node.operator === ts.SyntaxKind.MinusToken
        || node.operator === ts.SyntaxKind.TildeToken)) return [node.operand];
    if (!ts.isBinaryExpression(node)) return [];
    if ((node.operatorToken.kind === ts.SyntaxKind.EqualsEqualsToken
        || node.operatorToken.kind === ts.SyntaxKind.ExclamationEqualsToken)
      && (this.isNull(node.left) || this.isNull(node.right))) return [];
    const operators = new Set([
      ts.SyntaxKind.PlusToken, ts.SyntaxKind.MinusToken, ts.SyntaxKind.AsteriskToken, ts.SyntaxKind.SlashToken,
      ts.SyntaxKind.PercentToken, ts.SyntaxKind.AsteriskAsteriskToken, ts.SyntaxKind.LessThanToken,
      ts.SyntaxKind.LessThanEqualsToken, ts.SyntaxKind.GreaterThanToken, ts.SyntaxKind.GreaterThanEqualsToken,
      ts.SyntaxKind.EqualsEqualsToken, ts.SyntaxKind.ExclamationEqualsToken,
      ts.SyntaxKind.AmpersandToken, ts.SyntaxKind.BarToken, ts.SyntaxKind.CaretToken,
      ts.SyntaxKind.LessThanLessThanToken, ts.SyntaxKind.GreaterThanGreaterThanToken,
      ts.SyntaxKind.GreaterThanGreaterThanGreaterThanToken,
    ]);
    return operators.has(node.operatorToken.kind) ? [node.left, node.right] : [];
  }

  // The first position inside a thrown error's arguments where user code the
  // model doesn't see could run: a write (a `catch` reads the mutated value),
  // a call that isn't a built-in pure one, or a coercion on a non-primitive
  // operand. Returns `{kind, node}` or null.
  scanThrownArg(node, seen = new Set()) {
    if (ts.isComputedPropertyName(node) && !this.isPrimitiveType(this.scanTypeOf(node.expression))) {
      return { kind: "non-primitive value", node: node.expression };
    }
    if (ts.isClassExpression(node) || ts.isTaggedTemplateExpression(node)
      || (ts.isBinaryExpression(node) && [ts.SyntaxKind.InKeyword, ts.SyntaxKind.InstanceOfKeyword].includes(node.operatorToken.kind))) {
      return { kind: "call", node };
    }
    const write = writeTarget(node);
    if (write && !this.isBuiltinReceiver(node, write)) return { kind: "write", node };
    if (ts.isCallExpression(node) && !this.pureCall(node)) return { kind: "call", node };
    // A nested `new` runs its constructor: only error classes pass the same
    // check the outer `throw new` does.
    if (ts.isNewExpression(node)) {
      if (!this.errorConstructor(node, seen)) return { kind: "call", node };
      // A variable argument can run a getter or an iterator when the
      // constructor reads it (`Error` reads `options.cause`, `AggregateError`
      // consumes its list); an object or array literal's contents are data,
      // and `AggregateError`'s list may also be an array-typed value.
      const aggregate = this.builtinError(unwrap(node.expression)) && unwrap(node.expression).text === "AggregateError";
      if ((node.arguments ?? []).some((arg, index) => {
        let inner = arg;
        while (ts.isParenthesizedExpression(inner) || ts.isSatisfiesExpression(inner) || ts.isAsExpression(inner)) inner = inner.expression;
        return !this.isPrimitiveType(this.scanTypeOf(arg)) && !this.dataLiteral(inner)
          && !(index === 0 && aggregate && !ts.isArrayLiteralExpression(inner)
            && this.checker.isArrayType(this.scanTypeOf(arg)));
      })) return { kind: "non-primitive value", node };
    }
    if (this.coerces(node).some(operand => !this.isPrimitiveType(this.scanTypeOf(operand)))) return { kind: "non-primitive value", node };
    let bad = null;
    ts.forEachChild(node, child => bad ??= this.scanThrownArg(child, seen));
    return bad;
  }

  // The only calls that can appear inside a thrown error's arguments: ones that
  // can't touch the world — conversions, `Math`/`JSON.stringify`, and methods on
  // a primitive receiver, with primitive arguments (an object argument's
  // `toString`/`toJSON` can be user code). Anything else (a project function, a
  // declared effect, a lookalike method) could run an effect, write, or never
  // return, and the model doesn't see it.
  pureCall(node) {
    const primitive = type => this.isPrimitiveType(type);
    if (!node.arguments.every(arg => primitive(this.scanTypeOf(arg)))) return false;
    const callee = unwrap(node.expression);
    if (ts.isIdentifier(callee)) return ["String", "Number", "Boolean", "BigInt", "Symbol"].includes(callee.text) && !this.isLocal(callee);
    if (!ts.isPropertyAccessExpression(callee)) return false;
    const receiver = unwrap(callee.expression);
    if (ts.isIdentifier(receiver) && !this.isLocal(receiver)
      && (receiver.text === "Math" || (receiver.text === "JSON" && callee.name.text === "stringify"))) return true;
    return primitive(this.scanTypeOf(receiver));
  }

  // In `async` code a thrown error is an outcome: the promise rejects with it, and a `catch`
  // can read it. Only `Error` objects are thrown values: `throw new Error(message)`, the other
  // built-in error classes, and `throw e` for a caught `e`.
  rejecting(statement, env) {
    const thrown = unwrap(statement.expression);
    const caught = this.caughtVariable(thrown);
    if (caught && env.get(this.symbol(caught))?.exn) return [`Js.Eff.throw ${env.get(this.symbol(caught)).lean}`];
    if (!ts.isNewExpression(thrown) || !ts.isIdentifier(thrown.expression) || this.isLocal(thrown.expression)
      || !/^(Range|Type|Syntax|Reference|URI|Eval)?Error$/.test(thrown.expression.text)) {
      throw this.t.fail(statement, "only `throw new Error(message)`, another built-in error class, or rethrowing a caught error is supported in `async` code");
    }
    const args = thrown.arguments ?? [];
    if (args.length > 1) throw this.t.fail(thrown, "an error with options is not supported yet");
    if (args.length && !this.isText(args[0])) throw this.t.fail(thrown, "the message of a thrown error must be a string");
    const lines = [];
    const message = args.length ? this.convert(args[0], this.typeOf(args[0]), env, lines) : this.text("");
    return [...lines, `Js.Eff.throw ({ «name» := ${this.text(thrown.expression.text)}, message := ${message} } : Js.Exn)`];
  }

  variable(statement, rest, flow, env) {
    if (!(statement.declarationList.flags & ts.NodeFlags.BlockScoped)) throw this.t.fail(statement, "`var` is not supported");
    const lines = [];
    const next = new Map(env);
    for (const declaration of statement.declarationList.declarations) {
      if (!declaration.initializer) {
        this.unassigned(declaration, next, lines);
        continue;
      }
      if (ts.isIdentifier(declaration.name)) {
        const symbol = this.symbol(declaration.name);
        const init = unwrap(declaration.initializer);
        if (this.effMode && this.t.effectOf(this.typeOf(init), init)) {
          // The variable holds the `Effect`, not its result: a `:=` definition, used as the
          // `Eff` term `eff` produces for it. `yield*` and `return` then run it.
          const app = this.eff(init, next, lines);
          lines.push(`let ${this.rebind(symbol, next, { isEffect: true })} := ${app}`);
          continue;
        }
        // `const svc = yield* Tag`: the variable is that service's handle — registering its
        // type first is what makes `svc.method(...)` a `Tag#method` effect call.
        const svc = this.serviceAskOf(init);
        const value = this.convert(declaration.initializer, this.declaredType(symbol, declaration.name), next, lines);
        lines.push(`let ${this.rebind(symbol, next, svc?.entry ? { service: svc.tag.name } : {})} ← Result.ok (${value})`);
        continue;
      }
      if (ts.isArrayBindingPattern(declaration.name)) {
        this.refuseHandle(declaration.initializer, declaration);
        const tupleType = this.typeOf(declaration.initializer);
        if (!this.checker.isTupleType(tupleType)) {
          throw this.t.fail(declaration, "array destructuring is only supported on fixed-length tuples");
        }
        const source = this.expression(declaration.initializer, next, lines);
        this.tupleBindings(declaration.name, source, tupleType, next, lines);
        continue;
      }
      if (!ts.isObjectBindingPattern(declaration.name)) throw this.t.fail(declaration, "array destructuring is only supported on fixed-length tuples");
      this.refuseHandle(declaration.initializer, declaration);
      this.leanOf(this.typeOf(declaration.initializer), declaration);
      for (const element of declaration.name.elements) {
        if (ts.isIdentifier(element.name)) this.refuseCut(element, declaration.initializer, element.propertyName?.getText() ?? element.name.text);
      }
      const source = this.expression(declaration.initializer, next, lines);
      for (const element of declaration.name.elements) {
        if (element.dotDotDotToken || element.initializer || !ts.isIdentifier(element.name)) {
          throw this.t.fail(element, "only plain destructuring is supported for now");
        }
        const field = element.propertyName?.getText() ?? element.name.text;
        lines.push(`let ${this.rebind(this.symbol(element.name), next)} ← Result.ok (${source}.${name(field)})`);
      }
    }
    return [...lines, ...this.block(rest, flow, next)];
  }

  tupleBindings(pattern, source, tupleType, env, lines) {
    const elements = this.t.fixedTuple(tupleType, pattern);
    pattern.elements.forEach((element, index) => {
      if (ts.isOmittedExpression(element)) return;
      if (element.dotDotDotToken) throw this.t.fail(element, "rest tuple destructuring is not supported");
      if (element.initializer) throw this.t.fail(element, "default values in tuple destructuring are not supported");
      if (element.propertyName) throw this.t.fail(element, "this tuple destructuring shape is not supported yet");
      if (index >= elements.length) throw this.t.fail(element, `tuple destructuring index ${index} is outside the fixed tuple length ${elements.length}`);
      const type = elements[index];
      const projected = this.tupleProjection(source, index, elements.length);
      if (ts.isIdentifier(element.name)) {
        lines.push(`let ${this.rebind(this.symbol(element.name), env)} ← Result.ok (${projected})`);
        return;
      }
      if (ts.isArrayBindingPattern(element.name) && this.checker.isTupleType(type)) {
        this.tupleBindings(element.name, projected, type, env, lines);
        return;
      }
      throw this.t.fail(element, "only names, holes and nested fixed-tuple patterns are supported in tuple destructuring");
    });
  }

  // `let x;` and `let x: T;`. Until it is assigned the variable holds `undefined`, which the
  // view shows as `none` and never reads: a read before the assignment is refused, and so is
  // a join where one path leaves it unassigned. TypeScript's own flow type is the guide for
  // the type of `let x;`, so every read has to agree with every assignment.
  unassigned(declaration, env, lines) {
    if (!ts.isIdentifier(declaration.name) || declaration.exclamationToken) throw this.t.fail(declaration, "a declaration without a value needs a plain name");
    const symbol = this.symbol(declaration.name);
    let type;
    if (declaration.type) type = this.checker.getTypeFromTypeNode(declaration.type);
    else {
      const wrote = [], read = [];
      const walk = node => {
        if (ts.isIdentifier(node) && node !== declaration.name && this.symbol(node) === symbol) {
          const parent = node.parent;
          if (ts.isBinaryExpression(parent) && parent.left === node && parent.operatorToken.kind === ts.SyntaxKind.EqualsToken) wrote.push(parent.right);
          else read.push(node);
        }
        ts.forEachChild(node, walk);
      };
      walk(this.fn);
      if (!wrote.length) throw this.t.fail(declaration, `\`${declaration.name.text}\` is never assigned`);
      const lean = new Set(wrote.map(w => this.leanOf(this.checker.getBaseTypeOfLiteralType(this.typeOf(w)), w)));
      if (lean.size !== 1 || lean.has(undefined)) throw this.t.fail(declaration, `\`${declaration.name.text}\` is assigned values of different types; write its type`);
      type = this.checker.getBaseTypeOfLiteralType(this.typeOf(wrote[0]));
      for (const use of read) {
        if (this.leanOf(this.typeOf(use), use) !== [...lean][0]) throw this.t.fail(use, `\`${declaration.name.text}\` may be read before it is assigned`);
      }
    }
    const lean = this.leanOf(type, declaration);
    if (!lean) throw this.t.fail(declaration, "the type of this variable is not supported yet");
    if (this.nullable(type) || type.flags & ts.TypeFlags.Any) throw this.t.fail(declaration, "a declaration without a value can't hold `null`, `undefined` or `any` yet");
    this.evolving.set(symbol, type);
    lines.push(`let ${this.rebind(symbol, env, { unassigned: true })} ← Result.ok (none : Option ${lean})`);
  }

  // An expression used as a statement: an assignment, an update or a call.
  effect(statement, rest, flow, env) {
    const node = unwrap(statement.expression);
    const lines = [];
    const next = new Map(env);
    if (ts.isBinaryExpression(node) && ts.isAssignmentOperator(node.operatorToken.kind)) {
      this.assign(node, next, lines);
    } else if (ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node)) {
      if (!isUpdate(node)) throw this.t.fail(node, "this statement has no effect");
      const target = unwrap(node.operand);
      const op = node.operator === ts.SyntaxKind.PlusPlusToken ? ts.SyntaxKind.PlusToken : ts.SyntaxKind.MinusToken;
      this.update(target, op, ONE, next, lines);
    } else if (ts.isCallExpression(node)) {
      if (this.effMode && this.t.effectOf(this.typeOf(node), node)) {
        // The `Effect` is dropped, so JavaScript only builds it: bind the `Eff` term without running it.
        lines.push(`let ${this.fresh()} := ${this.eff(node, next, lines)}`);
      } else if (!this.mutation(node, next, lines)) this.expression(node, next, lines);
    } else if (ts.isAwaitExpression(node) || ts.isYieldExpression(node)) {
      this.expression(node, next, lines);
    } else {
      throw this.t.fail(node, "this statement is not supported yet");
    }
    return [...lines, ...this.block(rest, flow, next)];
  }

  // `xs.push(v)` and friends, used as statements on an owned array.
  mutation(node, env, lines) {
    const callee = unwrap(node.expression);
    if (!ts.isPropertyAccessExpression(callee) || !MUTATING.has(callee.name.text)) return false;
    if (this.isCollection(callee.expression)) return this.collectionWrite(callee, node, env, lines);
    if (this.checker.isTupleType(this.typeOf(callee.expression))) {
      throw this.t.fail(node, "mutation of a fixed tuple is not supported");
    }
    if (!this.isArray(callee.expression)) return false;
    const receiver = unwrap(callee.expression);
    const symbol = this.symbol(receiver);
    const list = this.current(symbol, env);
    const item = this.checker.getTypeArguments(this.checker.getApparentType(this.typeOf(receiver)))[0];
    const items = () => `[${node.arguments.map(a => this.convert(a, item, env, lines)).join(", ")}]`;
    let value;
    switch (callee.name.text) {
      case "push": value = `${list} ++ ${items()}`; break;
      case "unshift": value = `${items()} ++ ${list}`; break;
      case "pop": value = `${list}.dropLast`; break;
      case "shift": value = `${list}.tail`; break;
      case "reverse": value = `${list}.reverse`; break;
      default: throw this.t.fail(node, `\`${callee.name.text}\` is not supported yet`);
    }
    lines.push(`let ${this.rebind(symbol, env)} ← Result.ok (${value})`);
    return true;
  }

  collectionWrite(callee, node, env, lines) {
    const receiver = unwrap(callee.expression);
    const symbol = this.symbol(receiver);
    const current = this.current(symbol, env);
    const { kind, args: types } = this.t.collection(this.typeOf(receiver));
    const args = node.arguments;
    const arg = index => this.convert(args[index], types[index], env, lines);
    let value;
    if (kind === "Map" && callee.name.text === "set") value = `Js.dictSet ${current} ${arg(0)} ${arg(1)}`;
    else if (kind === "Map" && callee.name.text === "delete") value = `Js.dictDelete ${current} ${arg(0)}`;
    else if (kind === "Set" && callee.name.text === "add") value = `Js.setAdd ${current} ${arg(0)}`;
    else if (kind === "Set" && callee.name.text === "delete") value = `Js.setDelete ${current} ${arg(0)}`;
    else if (callee.name.text === "clear") value = "[]";
    else throw this.t.fail(node, `\`${callee.name.text}\` is not supported yet`);
    lines.push(`let ${this.rebind(symbol, env)} ← Result.ok (${value})`);
    return true;
  }

  // `x.field = v` and `xs[i] = v` on an owned value.
  writeInto(node, env, lines) {
    const target = unwrap(node.left);
    if (node.operatorToken.kind !== ts.SyntaxKind.EqualsToken) throw this.t.fail(node, "only `=` is supported on a field or element for now");
    const owner = unwrap(target.expression);
    const symbol = this.symbol(owner);
    const current = this.current(symbol, env);
    if (this.isDict(owner)) {
      const key = ts.isElementAccessExpression(target) ? this.dictKey(target.argumentExpression, env, lines) : this.text(target.name.text);
      const value = this.convert(node.right, this.dictItem(owner), env, lines);
      lines.push(`let ${this.rebind(symbol, env)} ← Js.recSet ${current} ${key} ${value}`);
      return;
    }
    if (ts.isElementAccessExpression(target)) {
      if (this.checker.isTupleType(this.typeOf(owner))) throw this.t.fail(target, "mutation of a fixed tuple is not supported");
      const item = this.checker.getTypeArguments(this.checker.getApparentType(this.typeOf(owner)))[0];
      const value = this.convert(node.right, item, env, lines);
      const index = this.numeric(target.argumentExpression, env, lines);
      lines.push(`let ${this.rebind(symbol, env)} ← Js.setAt ${current} ${index} ${value}`);
      return;
    }
    const property = this.checker.getPropertyOfType(this.typeOf(owner), target.name.text);
    const slot = this.checker.getTypeOfSymbolAtLocation(property, property.valueDeclaration);
    const declared = property.flags & ts.SymbolFlags.Optional ? this.optionalSlot(slot) : slot;
    const value = this.convert(node.right, declared, env, lines);
    lines.push(`let ${this.rebind(symbol, env)} ← Result.ok ({ ${current} with ${name(target.name.text)} := ${value} } : ${this.t.type(this.typeOf(owner), owner)})`);
  }

  assign(node, env, lines) {
    const target = unwrap(node.left);
    if (ts.isObjectLiteralExpression(target) || ts.isArrayLiteralExpression(target)) throw this.t.fail(target, "this write is not supported yet");
    if (!ts.isIdentifier(target)) return this.writeInto(node, env, lines);
    const symbol = this.symbol(target);
    if (env.get(symbol)?.present) throw this.t.fail(node, "assigning to a variable inside its own null check is not supported yet");
    const op = node.operatorToken.kind;
    if (op === ts.SyntaxKind.EqualsToken) {
      const value = this.convert(node.right, this.declaredType(symbol, target), env, lines);
      lines.push(`let ${this.rebind(symbol, env)} ← Result.ok (${value})`);
      return;
    }
    const base = COMPOUND[op];
    if (!base) throw this.t.fail(node, "this assignment operator is not supported yet");
    this.update(target, base, node.right, env, lines);
  }

  update(target, op, operand, env, lines) {
    if (!ts.isIdentifier(target)) throw this.t.fail(target, "assigning to a field or element is not supported yet");
    const left = this.expression(target, env, lines);
    const value = this.arithmetic(op, target, left, operand, env, lines);
    lines.push(`let ${this.rebind(this.symbol(target), env)} ← Result.ok (${value})`);
  }

  // Paths that end by returning, breaking or throwing.
  exits(node) {
    if (ts.isReturnStatement(node) || ts.isThrowStatement(node) || ts.isBreakStatement(node) || ts.isContinueStatement(node)) return true;
    if (ts.isBlock(node)) return node.statements.some(s => this.exits(s));
    if (ts.isIfStatement(node)) return Boolean(node.elseStatement) && this.exits(node.thenStatement) && this.exits(node.elseStatement);
    return false;
  }

  // A test that narrows, as a function producing the branch lines: a single
  // null check, or a `&&`/`||`/`!` combination that splits into nested tests.
  testNarrowing(test, env) {
    return this.splits(test) ? arm => this.splitTest(test, env, arm) : this.narrowing(test, env);
  }

  // A test whose left side narrows, such as `x !== null && x.y > 0`, is two
  // nested tests, so that the right side and the branch see the narrowed value.
  splitTest(test, env, arm) {
    test = unwrap(test);
    if (ts.isBinaryExpression(test) && test.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken) {
      const narrowed = this.narrowing(test.left, env);
      if (narrowed) return narrowed((onPath, next) => (onPath ? this.splitTest(test.right, next, arm) : arm(false, next)));
    }
    if (ts.isBinaryExpression(test) && test.operatorToken.kind === ts.SyntaxKind.BarBarToken) {
      const narrowed = this.narrowing(test.left, env);
      if (narrowed) return narrowed((onPath, next) => (onPath ? arm(true, next) : this.splitTest(test.right, next, arm)));
    }
    const narrowed = this.narrowing(test, env);
    if (narrowed) return narrowed(arm);
    const lines = [];
    const condition = this.condition(test, env, lines);
    return [...lines, `if ${condition} then`, ...this.indent(arm(true, env)), "else", ...this.indent(arm(false, env))];
  }

  splits(test) {
    test = unwrap(test);
    return ts.isBinaryExpression(test) && (test.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken || test.operatorToken.kind === ts.SyntaxKind.BarBarToken)
      && Boolean(this.narrowing(test.left, new Map()));
  }

  conditional(statement, rest, flow, env) {
    const whenTrue = statement.thenStatement;
    const whenFalse = statement.elseStatement;
    const trueExits = this.exits(whenTrue);
    const falseExits = whenFalse ? this.exits(whenFalse) : false;
    const narrowed = this.testNarrowing(statement.expression, env);

    // Neither branch leaves, so both can join the code that follows.
    if (!trueExits && !falseExits && rest.length && !this.jumps(whenTrue) && !this.jumps(whenFalse)) {
      const vars = this.assignedIn([whenTrue, whenFalse]);
      const join = this.joinFlow(vars, flow);
      const arm = (onPath, branchEnv) => {
        const chosen = onPath ? whenTrue : whenFalse;
        return this.block(chosen ? [chosen] : [], join, new Map(branchEnv));
      };
      if (narrowed) {
        const arms = narrowed(arm);
        const after = new Map(env);
        return [`let ${this.pattern(vars, after)} ← do`, ...this.indent(arms), ...this.block(rest, flow, after)];
      }
      const lines = [];
      const test = this.condition(statement.expression, env, lines);
      const thenLines = arm(true, env), elseLines = arm(false, env);
      const after = new Map(env);
      return [...lines, `let ${this.pattern(vars, after)} ← if ${test} then`, ...this.indent(this.indent(thenLines)),
        "  else", ...this.indent(this.indent(elseLines)), ...this.block(rest, flow, after)];
    }

    // Otherwise each branch continues with its own copy of what follows.
    const thenPath = trueExits ? [whenTrue] : [whenTrue, ...rest];
    const elsePath = falseExits ? [whenFalse] : [...(whenFalse ? [whenFalse] : []), ...rest];
    const arm = (onPath, branchEnv) => this.block(onPath ? thenPath : elsePath, flow, new Map(branchEnv));
    if (narrowed) return narrowed(arm);
    const lines = [];
    const test = this.condition(statement.expression, env, lines);
    return [...lines, `if ${test} then`, ...this.indent(arm(true, env)), "else", ...this.indent(arm(false, env))];
  }

  // `try`: the catch block runs only for a thrown exception. A value that left
  // the model stays a failure, so it can't be mistaken for one.
  attempt(statement, rest, flow, env) {
    if (this.async) return this.settling(statement, rest, flow, env);
    if (statement.finallyBlock) throw this.t.fail(statement, "`finally` is not supported yet");
    const clause = statement.catchClause;
    if (clause.variableDeclaration && this.usedIn(clause.variableDeclaration, clause.block)) {
      throw this.t.fail(clause, "reading the caught value is not supported yet");
    }
    const attempted = statement.tryBlock;
    if (this.assignedIn([attempted]).length) {
      throw this.t.fail(attempted, "assigning to an outer variable inside `try` is not supported yet");
    }
    const bothReturn = this.jumps(attempted) || this.jumps(clause.block);
    let inner = flow, vars = null;
    if (!bothReturn) {
      vars = this.assignedIn([clause.block]);
      inner = this.joinFlow(vars, flow);
    } else if (!this.exits(attempted) || !this.exits(clause.block)) {
      throw this.t.fail(statement, "`try` must either always return or never return for now");
    }
    const body = [...this.indent(this.block([...attempted.statements], inner, new Map(env))),
      ") (do", ...this.indent(this.block([...clause.block.statements], inner, new Map(env))), ")"];
    if (!vars) return ["Js.attempt (do", ...body];
    const after = new Map(env);
    return [`let ${this.pattern(vars, after)} ← Js.attempt (do`, ...body, ...this.block(rest, flow, after)];
  }

  // `try`/`catch`/`finally` in `async` code. A rejected `await` and a `throw` are caught; leaving the
  // model (`Result.fail`) is not. The caught value is an `Error` object, and `catch (e)` can read
  // its `name` and `message`, test `e instanceof Error`, or throw it again.
  settling(statement, rest, flow, env) {
    const clause = statement.catchClause;
    const attempted = statement.tryBlock;
    const cleanup = statement.finallyBlock;
    if (this.assignedIn([attempted]).length) {
      throw this.t.fail(attempted, "assigning to an outer variable inside `try` is not supported yet");
    }
    if (cleanup && (this.jumps(cleanup) || this.assignedIn([cleanup]).length)) {
      throw this.t.fail(cleanup, "`finally` that returns, jumps or assigns an outer variable is not supported yet");
    }
    const bothReturn = this.jumps(attempted) || (clause && this.jumps(clause.block));
    let inner = flow, vars = null;
    if (!bothReturn) {
      vars = clause ? this.assignedIn([clause.block]) : [];
      inner = this.joinFlow(vars, flow);
    } else if (!this.exits(attempted) || (clause && !this.exits(clause.block))) {
      throw this.t.fail(statement, "`try` must either always return or never return for now");
    }
    // `return p` inside `try` would leave the promise uncaught; every call here is awaited, so `return await` is what runs.
    const wasCatchable = this.catchable ?? 0;
    this.catchable = wasCatchable + (clause ? 1 : 0);
    const body = this.indent(this.block([...attempted.statements], inner, new Map(env)));
    this.catchable = wasCatchable;
    let code = ["(do", ...body, ")"];
    if (clause) {
      const handlerEnv = new Map(env);
      const declaration = clause.variableDeclaration;
      let parameter = "_";
      if (declaration) {
        if (!ts.isIdentifier(declaration.name)) throw this.t.fail(clause, "a destructured catch variable is not supported");
        parameter = this.rebind(this.symbol(declaration.name), handlerEnv, { exn: true });
      }
      const handler = this.indent(this.block([...clause.block.statements], inner, handlerEnv));
      code = ["Js.Eff.tryCatch", ...this.indent(code), `  (fun ${parameter} => do`, ...this.indent(handler), "  )"];
    }
    if (cleanup) {
      const done = this.indent(this.block([...cleanup.statements], this.joinFlow([], flow), new Map(env)));
      code = ["Js.Eff.tryFinally", ...this.indent(clause ? ["(", ...this.indent(code), ")"] : code), "  (do", ...this.indent(done), "  )"];
    }
    if (bothReturn) return code;
    const after = new Map(env);
    const pattern = vars.length ? this.pattern(vars, after) : "_";
    return [`let ${pattern} ← ${code[0]}`, ...code.slice(1), ...this.block(rest, flow, after)];
  }

  usedIn(declaration, node) {
    const symbol = declaration.symbol ?? this.checker.getSymbolAtLocation(declaration.name);
    let used = false;
    const walk = current => {
      if (ts.isIdentifier(current) && this.symbol(current) === symbol) used = true;
      ts.forEachChild(current, walk);
    };
    walk(node);
    return used;
  }

  // ----------------------------------------------------------------- loops

  // `step` builds one iteration, given the flow for its body. `leaving` is what
  // the code after the loop can see, which excludes a `for` loop's counters.
  emitLoop(statement, vars, rest, flow, env, step, leaving = vars) {
    const returns = this.jumpsOut(statement);
    const inside = new Map(env);
    const pattern = vars.length ? this.pattern(vars, inside) : "()";
    const stateType = this.tupleType(vars, statement);
    const afterType = this.tupleType(leaving, statement);
    const leave = stepEnv => (returns
      ? `Result.ok (.done (.inr ${this.tuple(leaving, stepEnv)}))`
      : `Result.ok (.done ${this.tuple(leaving, stepEnv)})`);
    const again = stepEnv => [`Result.ok (.cont ${this.tuple(vars, stepEnv)})`];
    const body = {
      returns: flow.returns, result: flow.result,
      fall: null, cont: null, brk: stepEnv => [leave(stepEnv)],
      ret: value => [returns ? `Result.ok (.done (.inl ${value}))` : `Result.ok (.done ${value})`],
    };
    const lines = step(body, inside, leave, again);
    const result = returns ? `Sum (${flow.result}) (${afterType})` : afterType;
    const header = `(${this.async ? "Js.Eff.loop" : "Aeneas.Std.loop"} (fun (state : ${stateType}) => match state with | ${pattern} => do`;
    const call = [header, ...this.indent(lines), `) ${this.tuple(vars, env)} : ${this.async ? "Proofci.Effects.Eff" : "Result"} (${result}))`];
    const after = new Map(env);
    if (!returns) return [`let ${this.pattern(leaving, after)} ← ${call[0]}`, ...call.slice(1), ...this.block(rest, flow, after)];
    if (!flow.ret) throw this.t.fail(statement, "`return` here is not supported yet");
    const value = this.fresh();
    const carried = this.fresh();
    return [`let ${value} ← ${call[0]}`, ...call.slice(1), `match ${value} with`,
      `| .inl ${carried} =>`, ...this.indent(flow.ret(carried)),
      `| .inr ${this.pattern(leaving, after)} =>`, ...this.indent(this.block(rest, flow, after))];
  }

  jumpsOut(statement) {
    let found = false;
    const walk = node => {
      if (ts.isFunctionLike(node)) return;
      if (ts.isReturnStatement(node)) found = true;
      ts.forEachChild(node, walk);
    };
    walk(statement);
    return found;
  }

  whileLoop(statement, rest, flow, env) {
    const vars = this.assignedIn([statement]);
    return this.emitLoop(statement, vars, rest, flow, env, (body, inside, leave, again) => {
      const lines = [];
      const test = this.condition(statement.expression, inside, lines);
      const inner = this.block([statement.statement], { ...body, fall: again, cont: again }, new Map(inside));
      return [...lines, `if ${test} then`, ...this.indent(inner), "else", `  ${leave(inside)}`];
    });
  }

  forLoop(statement, rest, flow, env) {
    const initializer = statement.initializer;
    // `for (; test; update)` keeps its counter in a variable declared before the
    // loop: it is loop state like any other outer variable the loop writes, and
    // the code after the loop sees its last value.
    if (initializer && !ts.isVariableDeclarationList(initializer)) throw this.t.fail(statement, "a `for` loop needs a declaration");
    if (initializer && !(initializer.flags & ts.NodeFlags.BlockScoped)) throw this.t.fail(statement, "`var` is not supported");
    if (!statement.condition || !statement.incrementor) throw this.t.fail(statement, "a `for` loop needs a condition and an update");
    const lines = [];
    const start = new Map(env);
    for (const declaration of initializer?.declarations ?? []) {
      if (!ts.isIdentifier(declaration.name) || !declaration.initializer) throw this.t.fail(declaration, "a `for` loop needs plain declarations");
      const symbol = this.symbol(declaration.name);
      const value = this.convert(declaration.initializer, this.declaredType(symbol, declaration.name), start, lines);
      lines.push(`let ${this.rebind(symbol, start)} ← Result.ok (${value})`);
    }
    // The counters live in the loop's state, but nothing after the loop sees them.
    const counters = initializer ? this.declaredBy(initializer).filter(symbol => this.isWrittenIn(symbol, statement)) : [];
    const outer = this.assignedIn([statement]);
    const code = this.emitLoop(statement, [...counters, ...outer], rest, flow, start, (body, inside, leave, again) => {
      const head = [];
      const test = this.condition(statement.condition, inside, head);
      const advance = stepEnv => {
        const lines2 = [];
        const next = new Map(stepEnv);
        const change = unwrap(statement.incrementor);
        if (ts.isBinaryExpression(change)) this.assign(change, next, lines2);
        else if ((ts.isPrefixUnaryExpression(change) || ts.isPostfixUnaryExpression(change)) && isUpdate(change)) {
          const op = change.operator === ts.SyntaxKind.PlusPlusToken ? ts.SyntaxKind.PlusToken : ts.SyntaxKind.MinusToken;
          this.update(unwrap(change.operand), op, ONE, next, lines2);
        } else throw this.t.fail(change, "this `for` update is not supported yet");
        return [...lines2, ...again(next)];
      };
      const inner = this.block([statement.statement], { ...body, fall: advance, cont: advance }, new Map(inside));
      return [...head, `if ${test} then`, ...this.indent(inner), "else", `  ${leave(inside)}`];
    }, outer);
    return [...lines, ...code];
  }

  declaredBy(list) {
    return list.declarations.map(d => this.symbol(d.name));
  }

  isWrittenIn(symbol, node) {
    let found = false;
    const walk = current => {
      const write = writeTarget(current);
      if (write && this.symbol(rootOf(write)) === symbol) found = true;
      ts.forEachChild(current, walk);
    };
    walk(node);
    return found;
  }

  forEach(statement, call, rest, flow, env) {
    const callback = unwrap(call.arguments[0]);
    if (!ts.isIdentifier(callback.parameters[0].name)) throw this.t.fail(callback, "only a plain parameter is supported here for now");
    const body = ts.isBlock(callback.body) ? callback.body : ts.factory.createExpressionStatement(callback.body);
    if (!ts.isBlock(callback.body)) body.parent = callback;
    return this.walkArray(statement, unwrap(call.expression).expression, callback.parameters[0].name, body, rest, flow, env, true);
  }

  forOf(statement, rest, flow, env) {
    if (statement.awaitModifier) throw this.t.fail(statement, "`for await` is not supported");
    const iterated = this.isArray(statement.expression) || this.t.collection(this.typeOf(statement.expression))?.kind === "Set";
    if (!iterated) throw this.t.fail(statement.expression, "`for...of` is only supported on arrays and sets for now");
    const declaration = statement.initializer.declarations?.[0];
    if (!declaration || !ts.isIdentifier(declaration.name)) throw this.t.fail(statement, "`for...of` needs a plain variable for now");
    return this.walkArray(statement, statement.expression, declaration.name, statement.statement, rest, flow, env, false);
  }

  walkArray(statement, array, variable, loopBody, rest, flow, env, isCallback) {
    const lines = [];
    const start = new Map(env);
    const iterated = this.expression(array, start, lines);
    const remaining = { name: this.fresh(), leanType: this.t.type(this.typeOf(array), statement) };
    start.set(remaining, { lean: remaining.name });
    this.taken.add(remaining.name);
    lines.push(`let ${remaining.name} ← Result.ok (${iterated})`);
    const outer = this.assignedIn([statement]);
    const element = this.symbol(variable);
    const code = this.emitLoop(statement, [remaining, ...outer], rest, flow, start, (body, inside, leave, again) => {
      const next = new Map(inside);
      const head = this.rebind(element, next);
      const tail = this.fresh();
      next.set(remaining, { lean: tail });
      // In a callback, `return` only ends this call.
      const loopFlow = { ...body, fall: again, cont: again, ...(isCallback ? { ret: (_value, stepEnv) => again(stepEnv), brk: null, discard: true } : {}) };
      const inner = this.block([loopBody], loopFlow, next);
      return [`match ${this.current(remaining, inside)} with`, `| [] =>`, `  ${leave(inside)}`, `| ${head} :: ${tail} =>`, ...this.indent(inner)];
    }, outer);
    return [...lines, ...code];
  }

  indent(lines) { return lines.map(l => `  ${l}`); }

  // `x === null` and `x !== null` on a variable become a `match`, so that the
  // branch where it is present sees the plain value.
  narrowing(test, env) {
    test = unwrap(test);
    // A test on an `unknown` parameter narrows nothing the model keeps: it is a plain condition.
    if (this.unknownSubject(test) || (ts.isBinaryExpression(test) && [test.left, test.right].some(side => {
      side = unwrap(side);
      return this.unknownSubject(side) || (ts.isTypeOfExpression(side) && this.unknownSubject(side.expression));
    }))) return undefined;
    if (ts.isPrefixUnaryExpression(test) && test.operator === ts.SyntaxKind.ExclamationToken) {
      const inner = this.testNarrowing(test.operand, env);
      return inner && (arm => inner((onPath, branchEnv) => arm(!onPath, branchEnv)));
    }
    // `if (x)` on a nullable object: objects are always truthy.
    if (ts.isIdentifier(test) && this.nullable(this.declaredType(this.symbol(test), test))) {
      const inner = this.checker.getNonNullableType(this.declaredType(this.symbol(test), test));
      if (inner.flags & ts.TypeFlags.Object) {
        const symbol = this.symbol(test);
        return arm => {
          const next = new Map(env);
          const lean = this.rebind(symbol, next, { present: true });
          return [`match ${this.current(symbol, env)} with`, "| none =>", ...this.indent(arm(false, env)), `| some ${lean} =>`, ...this.indent(arm(true, next))];
        };
      }
    }
    const truthy = this.truthyNarrowing(test, env);
    if (truthy) return truthy;
    const typeofTest = this.typeofUndefinedTest(test);
    if (typeofTest) {
      this.checkTypeofUndefined(typeofTest, test);
      const symbol = this.symbol(typeofTest.subject);
      const allowed = this.typeOf(typeofTest.subject);
      if (!allowed.isUnion()) throw this.t.fail(test, `\`typeof x === "undefined"\` does not narrow a value already typed \`undefined\``);
      const lean = this.current(symbol, env);
      return arm => {
        const next = new Map(env);
        const inner = this.rebind(symbol, next, { present: true });
        return [`match ${lean} with`, "| none =>", ...this.indent(arm(typeofTest.equal, env)), `| some ${inner} =>`, ...this.indent(arm(!typeofTest.equal, next))];
      };
    }
    if (!ts.isBinaryExpression(test)) return undefined;
    const op = test.operatorToken.kind;
    const equal = op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.EqualsEqualsToken;
    const different = op === ts.SyntaxKind.ExclamationEqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsToken;
    if (!equal && !different) return undefined;
    const [variable, other] = this.isNull(test.right) ? [unwrap(test.left), test.right] : [unwrap(test.right), test.left];
    if (!this.isNull(other)) return undefined;
    if (this.isFieldPath(variable)) return this.narrowField(variable, other, op, equal, env);
    const chained = this.narrowOptionalField(variable, other, op, equal, env);
    if (chained) return chained;
    if (this.regexMatch(variable)) return undefined;
    if (!ts.isIdentifier(variable)) return undefined;
    const symbol = this.symbol(variable);
    // `===` tells null from undefined, and a type only ever allows one of them
    // here, so testing for the other one is always false.
    const strict = op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsEqualsToken;
    const allowed = this.declaredType(symbol, variable);
    const wanted = this.isUndefined(unwrap(other)) ? ts.TypeFlags.Undefined : ts.TypeFlags.Null;
    const kinds = allowed.isUnion() ? allowed.types.filter(t => t.flags & (ts.TypeFlags.Null | ts.TypeFlags.Undefined)).length : 0;
    if (strict && !(allowed.isUnion() && allowed.types.some(t => t.flags & wanted))) {
      throw this.t.fail(test, "this null check is always false, because the type allows the other nullish value");
    }
    if (strict && kinds > 1) throw this.t.fail(test, "`===` can't tell `null` from `undefined` here; use `== null`");
    const lean = this.current(symbol, env);
    return arm => {
      const next = new Map(env);
      const inner = this.rebind(symbol, next, { present: true });
      return [`match ${lean} with`, "| none =>", ...this.indent(arm(equal, env)), `| some ${inner} =>`, ...this.indent(arm(!equal, next))];
    };
  }

  // `if (x)` on an optional string, number or field: a present value can still be
  // falsy, so the test comes first and the value is only read on the truthy side.
  truthyNarrowing(test, env) {
    const field = ts.isPropertyAccessExpression(test) && this.isFieldPath(test);
    if (!ts.isIdentifier(test) && !field) return undefined;
    const declared = this.typeOf(test);
    if (!declared.isUnion() || !this.nullable(declared)) return undefined;
    const lines = [];
    const value = this.expression(test, env, lines);
    if (lines.length) return undefined;
    const condition = this.present(value, this.checker.getNonNullableType(declared), test);
    return arm => {
      const next = new Map(env);
      let lean;
      if (ts.isIdentifier(test)) lean = this.rebind(this.symbol(test), next, { present: true });
      else {
        lean = this.fresh();
        next.set(this.fieldKey(test), { lean });
      }
      return [`if ${condition} then`, ...this.indent([`let ${lean} ← Js.unwrap ${value}`, ...arm(true, next)]), "else", ...this.indent(arm(false, env))];
    };
  }

  // `a.b.c`, with no calls, so reading it twice can't change anything.
  isFieldPath(node) {
    node = unwrap(node);
    if (!ts.isPropertyAccessExpression(node) || node.questionDotToken) return false;
    const owner = unwrap(node.expression);
    return ts.isIdentifier(owner) || this.isFieldPath(owner);
  }

  fieldKey(node) {
    const path = n => {
      n = unwrap(n);
      if (ts.isIdentifier(n)) return n.text;
      if (ts.isPropertyAccessExpression(n)) {
        const base = path(n.expression);
        return base ? `${base}.${n.name.text}` : undefined;
      }
      return undefined;
    };
    const key = path(node);
    return key ? `field:${key}` : `field:${unwrap(node).getText()}`;
  }

  // `obj?.field !== undefined` establishes both that `obj` is present and that
  // its field is. The chain's flattened value is matched once; on the present
  // path the object unwrap cannot fail, and direct `obj.field` reads use the
  // narrowed field binding.
  narrowOptionalField(field, other, op, equal, env) {
    field = unwrap(field);
    if (!ts.isPropertyAccessExpression(field) || !field.questionDotToken) return undefined;
    const object = unwrap(field.expression);
    if (!ts.isIdentifier(object) || !this.symbol(object)) return undefined;
    const objectType = this.typeOf(object);
    if (!this.nullable(objectType)) return this.narrowField(field, other, op, equal, env);

    const strict = op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsEqualsToken;
    const declared = this.typeOf(field);
    const kinds = declared.isUnion() ? declared.types.filter(t => t.flags & (ts.TypeFlags.Null | ts.TypeFlags.Undefined)) : [];
    const wanted = this.isUndefined(unwrap(other)) ? ts.TypeFlags.Undefined : ts.TypeFlags.Null;
    if (!kinds.length) throw this.t.fail(field, "this optional chain can't be null here");
    if (strict && !kinds.some(t => t.flags & wanted)) throw this.t.fail(field, "this null check is always false, because the type allows the other nullish value");
    if (strict && kinds.length > 1) throw this.t.fail(field, "`===` can't tell `null` from `undefined` here; use `== null`");

    const lines = [];
    const value = this.expression(field, env, lines);
    if (lines.length) throw this.t.fail(field, "this null check is not supported yet");
    const symbol = this.symbol(object);
    const objectValue = this.current(symbol, env);
    return arm => {
      const next = new Map(env);
      const objectLean = this.rebind(symbol, next, { present: true });
      const fresh = this.fresh();
      next.set(`field:${object.text}.${field.name.text}`, { lean: fresh });
      return [`match ${value} with`, "| none =>", ...this.indent(arm(equal, env)), `| some ${fresh} =>`,
        ...this.indent([`let ${objectLean} ← Js.unwrap ${objectValue}`, ...arm(!equal, next)])];
    };
  }

  narrowField(field, other, op, equal, env) {
    const strict = op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsEqualsToken;
    const declared = this.typeOf(field);
    const kinds = declared.isUnion() ? declared.types.filter(t => t.flags & (ts.TypeFlags.Null | ts.TypeFlags.Undefined)) : [];
    const wanted = this.isUndefined(unwrap(other)) ? ts.TypeFlags.Undefined : ts.TypeFlags.Null;
    if (!kinds.length) throw this.t.fail(field, "this field can't be null here");
    if (strict && !kinds.some(t => t.flags & wanted)) throw this.t.fail(field, "this null check is always false, because the type allows the other nullish value");
    if (strict && kinds.length > 1) throw this.t.fail(field, "`===` can't tell `null` from `undefined` here; use `== null`");
    const lines = [];
    const value = this.expression(field, env, lines);
    if (lines.length) throw this.t.fail(field, "this null check is not supported yet");
    return arm => {
      const next = new Map(env);
      const fresh = this.fresh();
      next.set(this.fieldKey(field), { lean: fresh });
      return [`match ${value} with`, "| none =>", ...this.indent(arm(equal, env)), `| some ${fresh} =>`, ...this.indent(arm(!equal, next))];
    };
  }

  // The statements of one case. `case "a": { ... }` holds them in a block.
  caseBody(clause) {
    const [only] = clause.statements;
    return clause.statements.length === 1 && ts.isBlock(only) ? [...only.statements] : [...clause.statements];
  }

  // `switch` on a string, number or field: the same tests Core runs, one after another.
  plainSwitch(statement, rest, flow, env) {
    const clauses = [...statement.caseBlock.clauses];
    const arms = [];
    let labels = [], fallback = [];
    for (const clause of clauses) {
      const isDefault = ts.isDefaultClause(clause);
      if (isDefault && clause !== clauses.at(-1)) throw this.t.fail(clause, "`default` must be the last case");
      if (isDefault && labels.length) throw this.t.fail(clause, "a case that shares `default` is not supported yet");
      if (!isDefault) labels.push(clause.expression);
      if (!clause.statements.length) {
        if (clause === clauses.at(-1)) throw this.t.fail(clause, "an empty last case is not supported yet");
        continue;
      }
      const statements = this.caseBody(clause);
      const last = statements.at(-1);
      if (last && ts.isBreakStatement(last) && !last.label) statements.pop();
      else if (clause !== clauses.at(-1) && !(last && (ts.isReturnStatement(last) || ts.isThrowStatement(last)))) throw this.t.fail(clause, "falling through to the next case is not supported");
      if (statements.some(s => this.containsBreak(s))) throw this.t.fail(clause, "only a final `break` is supported in a case");
      if (isDefault) fallback = statements;
      else arms.push({ labels, statements });
      labels = [];
    }
    const chain = i => {
      if (i === arms.length) return this.block([...fallback, ...rest], flow, new Map(env));
      const lines = [];
      const test = arms[i].labels.map(label => `(${this.equality({ left: statement.expression, right: label, operatorToken: { kind: ts.SyntaxKind.EqualsEqualsEqualsToken } }, env, lines)})`).join(" ∨ ");
      return [...lines, `if ${test} then`, ...this.indent(this.block([...arms[i].statements, ...rest], flow, new Map(env))), "else", ...this.indent(chain(i + 1))];
    };
    return chain(0);
  }

  switching(statement, rest, flow, env) {
    const subject = unwrap(statement.expression);
    const tagged = ts.isPropertyAccessExpression(subject) && subject.name.text === "kind" && ts.isIdentifier(subject.expression) && this.declareFor(subject.expression)?.kind === "tagged";
    const named = ts.isIdentifier(subject) && this.declareFor(subject)?.kind === "enum";
    if (!tagged && !named) {
      if (!ts.isIdentifier(subject) && !this.isFieldPath(subject)) throw this.t.fail(statement, "`switch` on this expression is not supported yet");
      return this.plainSwitch(statement, rest, flow, env);
    }
    let owner, shape;
    if (ts.isPropertyAccessExpression(subject) && subject.name.text === "kind" && ts.isIdentifier(subject.expression)) {
      owner = subject.expression;
      shape = this.declareFor(owner);
      if (shape?.kind !== "tagged") throw this.t.fail(statement, "`switch` on `.kind` needs a tagged union");
    } else if (ts.isIdentifier(subject)) {
      owner = subject;
      shape = this.declareFor(owner);
      if (shape?.kind !== "enum") throw this.t.fail(statement, "`switch` needs a tagged union or string-literal union");
    } else {
      throw this.t.fail(statement, "`switch` needs a tagged union or string-literal union");
    }
    const tags = shape.kind === "tagged" ? shape.variants.map(v => v.tag) : shape.tags;
    const arms = new Map();
    let fallback, pending = [];
    for (const clause of statement.caseBlock.clauses) {
      if (!ts.isDefaultClause(clause)) {
        const label = unwrap(clause.expression);
        if (!ts.isStringLiteral(label)) throw this.t.fail(clause, "case labels must be string literals");
        pending.push(label.text);
      }
      if (!clause.statements.length) {
        if (ts.isDefaultClause(clause)) throw this.t.fail(clause, "an empty `default` is not supported yet");
        continue;
      }
      const statements = [...clause.statements];
      const last = statements.at(-1);
      if (ts.isBreakStatement(last) && !last.label) statements.pop();
      else if (!this.exits(last) && clause !== statement.caseBlock.clauses.at(-1)) {
        throw this.t.fail(clause, "falling through to the next case is not supported");
      }
      if (statements.some(s => this.containsBreak(s))) throw this.t.fail(clause, "only a final `break` is supported in a case");
      for (const tag of pending) arms.set(tag, statements);
      if (ts.isDefaultClause(clause)) fallback = statements;
      pending = [];
    }
    const symbol = this.symbol(owner);
    const lines = [`match ${this.current(symbol, env)} with`];
    for (const tag of tags) {
      const statements = arms.get(tag) ?? fallback ?? [];
      const path = [...statements, ...rest];
      if (shape.kind === "enum") {
        lines.push(`| .${ctor(tag)} =>`, ...this.indent(this.block(path, flow, new Map(env))));
        continue;
      }
      const fields = shape.variants.find(v => v.tag === tag).fields;
      const bound = new Map(fields.map(f => [f, this.fresh()]));
      const next = new Map(env);
      next.set(symbol, { ...next.get(symbol), tag, bound });
      lines.push(`| .${ctor(tag)} ${[...bound.values()].join(" ")} =>`, ...this.indent(this.block(path, flow, next)));
    }
    return lines;
  }

  containsBreak(node) {
    let found = false;
    const walk = (current, inner) => {
      if (ts.isFunctionLike(current)) return;
      if (ts.isBreakStatement(current) && !inner) found = true;
      const nested = inner || ts.isIterationStatement(current, false) || ts.isSwitchStatement(current);
      ts.forEachChild(current, child => walk(child, nested));
    };
    walk(node, false);
    return found;
  }

  declareFor(node) {
    const type = this.declaredType(this.symbol(node), node);
    this.t.type(type, node);
    return this.t.shape(type);
  }

  // ----------------------------------------------------------- expressions

  // Reads `node` as `target`, wrapping it when a plain value flows into a
  // nullable slot. Two different named types are never treated as compatible,
  // because TypeScript's structural typing would let extra fields through.
  convert(node, target, env, lines) {
    // `x as unknown as T` keeps the refusal type assertions get below.
    const asserted = node.parent && (ts.isAsExpression(node.parent) || ts.isTypeAssertionExpression(node.parent)) && node.parent.expression === node;
    node = unwrap(node);
    if (target.flags & ts.TypeFlags.Unknown && !asserted) {
      const subject = this.unknownSubject(node);
      if (!subject) throw this.t.fail(node, "only an `unknown` parameter can be passed where `unknown` is expected");
      return this.current(subject, env);
    }
    // An `Effect` is not a value the model has: it can only be run (`yield*`, `return`,
    // `pipe`) — never passed where a plain value is read, where binding it would run it.
    if (this.effMode && this.t.effectOf(this.typeOf(node), node)) {
      throw this.t.fail(node, "an `Effect` can't be used as a value — `yield*` it, `pipe` it, or `return` it");
    }
    if (this.isNull(node)) {
      const undefinedValue = this.isUndefined(node);
      if (undefinedValue && target.flags & (ts.TypeFlags.Undefined | ts.TypeFlags.Void)) return "()";
      const kind = this.nothing(target);
      if (!kind) throw this.t.fail(node, `\`${undefinedValue ? "undefined" : "null"}\` where the type doesn't allow it`);
      if (kind === "both") throw this.t.fail(node, "the type allows both `null` and `undefined`, which `Option` cannot tell apart");
      if ((undefinedValue ? "undefined" : "null") !== kind) {
        throw this.t.fail(node, `\`${undefinedValue ? "undefined" : "null"}\` where the type's nullish value is \`${kind}\``);
      }
      return "none";
    }
    if (ts.isObjectLiteralExpression(node)) return this.wrapIf(target, this.record(node, target, env, lines), node);
    if (ts.isArrayLiteralExpression(node)) return this.wrapIf(target, this.arrayLiteral(node, target, env, lines), node);
    if (ts.isConditionalExpression(node)) return this.ternary(node, env, lines, target);
    if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.QuestionQuestionToken) return this.nullish(node, env, lines, target);
    if (this.isChoice(node)) return this.choice(node, env, lines, target);
    if (ts.isNewExpression(node) && this.isCollection(node)) return this.wrapIf(target, this.newCollection(node, target, env, lines), node);
    if (ts.isNewExpression(node) && bignumberCtorOf(ts, this.checker, node.expression)) return this.wrapIf(target, this.newBignumber(node, env, lines), node);
    if (ts.isStringLiteralLike(node)) {
      const plain = this.nullable(target) ? this.checker.getNonNullableType(target) : target;
      const lean = this.t.type(plain, node);
      if (lean !== "Js.Str") return this.wrapIf(target, `(.${ctor(node.text)} : ${lean})`, node);
    }
    const value = this.expression(node, env, lines);
    let fromType = this.narrowedType(node, env);
    // TS literal-narrowing shrinks a bound enum's type; the Lean binding keeps
    // the declared one, so `from` must be the declared enum when it differs.
    if (this.t.literalTags(fromType) && ts.isIdentifier(node)) {
      const symbol = this.symbol(node);
      if (symbol?.valueDeclaration) {
        const declared = this.declaredType(symbol, node);
        if (this.t.literalTags(declared) && this.t.type(declared, node) !== this.t.type(fromType, node)) fromType = declared;
      }
    }
    // A collapsed `null | undefined` value must not be laundered into a slot
    // where only one of those values is representable: the Lean encodings can
    // be the same even though the JavaScript meanings differ.
    if (this.nothing(fromType) === "both" && this.nothing(target) !== "both") {
      throw this.t.fail(node, "a value that may be `null` or `undefined` can't be used where only one nullish value is allowed");
    }
    const from = this.t.type(fromType, node);
    const to = this.t.type(target, node);
    if (from === to) return value;
    // A string-literal union is a Lean enumeration; a `Js.Str` context reads
    // its text through the generated `toJsStr` (`["day"].includes(v)`).
    if (to === "Js.Str" && from.startsWith("_root_.") && this.t.shape(fromType)?.kind === "enum") {
      return `(${from}.toJsStr ${value})`;
    }
    if (to === `(Option ${from})`) return `(some ${value})`;
    // Compiled without index checks, the project assumes this value is present.
    if (from === `(Option ${to})`) return this.bind(`Js.unwrap ${value}`, lines);
    // One string-literal union read as another (`{a,b}` used as `{a,b,c}`): the
    // source's members convert one to one. Read the other way, the members the
    // value can't hold (narrowed away by the checks the code ran) are a defect.
    const fromTags = this.t.literalTags(fromType), toTags = this.t.literalTags(target);
    if (fromTags && toTags) {
      if (fromTags.every(t => toTags.includes(t))) {
        return `(match ${value} with ${fromTags.map(t => `| .${ctor(t)} => .${ctor(t)}`).join(" ")})`;
      }
      if (toTags.every(t => fromTags.includes(t))) {
        return this.bind(`(match ${value} with ${fromTags.map(t => `| .${ctor(t)} => ${toTags.includes(t) ? `Result.ok .${ctor(t)}` : "Result.fail .panic"}`).join(" ")})`, lines);
      }
    }
    throw this.t.fail(node, `a \`${this.checker.typeToString(this.typeOf(node))}\` is used as a \`${this.checker.typeToString(target)}\`, which is not supported yet`);
  }

  optionalSlot(slot) {
    return this.nullable(slot) ? slot : this.checker.getUnionType?.([slot, this.checker.getUndefinedType()]) ?? slot;
  }

  arrayLiteral(node, target, env, lines) {
    const type = this.nullable(target) ? this.checker.getNonNullableType(target) : target;
    if (this.checker.isTupleType(type)) return this.tupleLiteral(node, type, env, lines);
    if (!this.checker.isArrayType(type)) throw this.t.fail(node, "this array literal has no array or fixed-tuple type");
    return this.arrayItems(node, this.checker.getTypeArguments(type)[0], type, env, lines);
  }

  tupleLiteral(node, type, env, lines) {
    const elements = this.t.fixedTuple(type, node);
    if (node.elements.length !== elements.length) {
      throw this.t.fail(node, "a fixed-tuple literal must write exactly the tuple's elements");
    }
    const parts = node.elements.map((element, index) => {
      if (ts.isOmittedExpression(element) || ts.isSpreadElement(element)) {
        throw this.t.fail(element, "holes and spreads are not supported in a fixed-tuple literal");
      }
      return this.convert(element, elements[index], env, lines);
    });
    if (!parts.length) return "()";
    if (parts.length === 1) return parts[0];
    return `(${parts.join(", ")})`;
  }

  tupleProjection(value, index, length) {
    if (length === 1) return value;
    const atomic = /^[A-Za-z_][A-Za-z0-9_.']*$|^«[^»]+»(?:\.[A-Za-z0-9_']+)*$/.test(value) || value.startsWith("(");
    const root = atomic ? value : `(${value})`;
    if (index === 0) return `${root}.1`;
    return `${root}${".2".repeat(index)}${index === length - 1 ? "" : ".1"}`;
  }

  arrayItems(node, item, type, env, lines) {
    const parts = [];
    let run = [];
    const flush = () => { if (run.length) parts.push(`[${run.join(", ")}]`); run = []; };
    for (const element of node.elements) {
      if (ts.isOmittedExpression(element)) throw this.t.fail(element, "arrays with holes are not supported");
      if (ts.isSpreadElement(element)) {
        flush();
        const set = this.t.collection(this.typeOf(element.expression))?.kind === "Set";
        if (!this.isArray(element.expression) && !set) throw this.t.fail(element, "only arrays and sets can be spread for now");
        parts.push(set ? this.expression(element.expression, env, lines) : this.convert(element.expression, type, env, lines));
      } else {
        run.push(this.convert(element, item, env, lines));
      }
    }
    flush();
    if (!parts.length) return `([] : (List ${this.t.type(item, node)}))`;
    return `(${parts.join(" ++ ")})`;
  }

  newCollection(node, target, env, lines) {
    const type = this.nullable(target) ? this.checker.getNonNullableType(target) : target;
    const args = node.arguments ?? [];
    const lean = this.t.type(type, node); // Checks the keys: objects compare by identity.
    if (!args.length) return `([] : ${lean})`;
    if (this.t.collection(type).kind !== "Set" || args.length !== 1 || !this.isArray(args[0])) {
      throw this.t.fail(node, "only an empty `new Map()`, or `new Set()` on an array, is supported for now");
    }
    // Written out in place, the items take the set's key type, which may be an enumeration.
    const items = unwrap(args[0]);
    const list = ts.isArrayLiteralExpression(items)
      ? this.arrayItems(items, this.t.collection(type).args[0], this.typeOf(items), env, lines)
      : this.convert(items, this.typeOf(items), env, lines);
    return `(Js.setOf ${list})`;
  }

  // The type of what `node` reads, given the branch it is in.
  narrowedType(node, env) {
    if (ts.isIdentifier(node)) {
      const symbol = this.symbol(node);
      const state = env.get(symbol);
      if (symbol?.valueDeclaration && !state) return this.declaredType(symbol, node);
    }
    return this.typeOf(node);
  }

  nullable(type) {
    return type.isUnion() && type.types.some(t => t.flags & (ts.TypeFlags.Null | ts.TypeFlags.Undefined));
  }

  wrapIf(target, value, node) {
    return this.nullable(target) ? `(some ${value})` : value;
  }

  record(node, target, env, lines) {
    const type = this.nullable(target) ? this.checker.getNonNullableType(target) : target;
    this.t.type(type, node);
    if (this.t.dictRecord(type)) {
      if (!node.properties.length) return `([] : ${this.t.type(type, node)})`;
      const [only] = node.properties;
      if (node.properties.length === 1 && ts.isSpreadAssignment(only) && this.isDict(only.expression)) return this.expression(only.expression, env, lines);
      throw this.t.fail(node, "a record of dynamic keys is only built empty (`{}`) or as a copy (`{ ...r }`)");
    }
    const shape = this.t.shape(type);
    if (!shape) throw this.t.fail(node, "an object literal needs a declared type");
    const fields = new Map();
    let base;
    for (const property of node.properties) {
      if (ts.isSpreadAssignment(property)) {
        if (node.properties[0] !== property) throw this.t.fail(property, "a spread must come first");
        if (this.checker.getIndexInfosOfType(this.checker.getApparentType(this.typeOf(property.expression))).length) {
          throw this.t.fail(property, "spreading a value with an index signature would drop the members it holds");
        }
        base = this.expression(property.expression, env, lines);
      } else if (ts.isPropertyAssignment(property) && (ts.isIdentifier(property.name) || ts.isStringLiteral(property.name))) {
        fields.set(property.name.text, property.initializer);
      } else if (ts.isShorthandPropertyAssignment(property)) {
        fields.set(property.name.text, property.name);
      } else {
        throw this.t.fail(property, "this kind of property is not supported yet");
      }
    }
    if (shape.kind === "record") {
      const properties = this.checker.getPropertiesOfType(type);
      const parts = [];
      for (const property of properties) {
        const value = fields.get(property.name);
        if (!value) {
          if (!base && property.flags & ts.SymbolFlags.Optional) parts.push(`${name(property.name)} := none`);
          continue;
        }
        const slot = this.checker.getTypeOfSymbolAtLocation(property, property.valueDeclaration);
        const declared = property.flags & ts.SymbolFlags.Optional ? this.optionalSlot(slot) : slot;
        if (this.t.cutFields.has(property.valueDeclaration)) {
          // The model holds a handle here, so only "nothing" can be written in its place.
          const inner = unwrap(value);
          const nothing = inner.kind === ts.SyntaxKind.NullKeyword || (ts.isIdentifier(inner) && inner.text === "undefined");
          if (nothing && this.nullable(slot)) { parts.push(`${name(property.name)} := none`); continue; }
          if (ts.isArrayLiteralExpression(inner) && !inner.elements.length) { parts.push(`${name(property.name)} := []`); continue; }
          throw this.t.fail(value, `\`${property.name}\` holds a value of the type it sits in, which the model cuts to an opaque handle: only \`null\`, \`undefined\` or \`[]\` can be written there`);
        }
        parts.push(`${name(property.name)} := ${this.convert(value, declared, env, lines)}`);
      }
      const leanType = this.t.type(type, node);
      return base ? `({ ${base} with ${parts.join(", ")} } : ${leanType})` : `({ ${parts.join(", ")} } : ${leanType})`;
    }
    if (shape.kind !== "tagged" || base) throw this.t.fail(node, "this object literal is not supported yet");
    const tagNode = fields.get("kind");
    if (!tagNode || !ts.isStringLiteralLike(unwrap(tagNode))) throw this.t.fail(node, "a union value needs a literal `kind`");
    const tag = unwrap(tagNode).text;
    const variant = shape.variants.find(v => v.tag === tag);
    const member = type.types.find(t => this.checker.getTypeOfSymbolAtLocation(t.getProperty("kind"), node).value === tag);
    const parts = variant.fields.map(field => {
      const property = member.getProperty(field);
      return this.convert(fields.get(field), this.checker.getTypeOfSymbolAtLocation(property, property.valueDeclaration), env, lines);
    });
    return `(.${ctor(tag)} ${parts.join(" ")})`;
  }

  // Binds what must be computed and returns an expression with no effects.
  expression(node, env, lines) {
    node = unwrap(node);
    this.lines = lines;
    if (ts.isNumericLiteral(node)) return this.t.number(Number(node.text), node);
    if (ts.isBigIntLiteral(node)) return `(${node.text.slice(0, -1).replace(/_/g, "")} : Int)`;
    if (node.kind === ts.SyntaxKind.TrueKeyword) return "true";
    if (node.kind === ts.SyntaxKind.FalseKeyword) return "false";
    if (ts.isIdentifier(node)) return this.identifier(node, env);
    if (ts.isPropertyAccessExpression(node)) return this.property(node, env, lines);
    if (ts.isArrayLiteralExpression(node)) return this.arrayLiteral(node, this.typeOf(node), env, lines);
    if (ts.isElementAccessExpression(node)) {
      const rawType = this.typeOf(node.expression);
      const tupleType = this.checker.getNonNullableType(rawType);
      if (this.checker.isTupleType(tupleType)) {
        if (node.questionDotToken) throw this.t.fail(node, "`?.[]` on a tuple is not supported yet");
        const elements = this.t.fixedTuple(tupleType, node.expression);
        const indexNode = unwrap(node.argumentExpression);
        if (!ts.isNumericLiteral(indexNode) || !/^\d+$/.test(indexNode.text)) {
          throw this.t.fail(node.argumentExpression, "tuple indexes must be integer literals");
        }
        const index = Number(indexNode.text);
        if (!Number.isSafeInteger(index) || index >= elements.length) {
          throw this.t.fail(node.argumentExpression, `tuple index ${indexNode.text} is outside the fixed tuple length ${elements.length}`);
        }
        const raw = this.expression(node.expression, env, lines);
        const value = this.nullable(rawType) ? this.bind(`Js.unwrap ${raw}`, lines) : raw;
        return this.tupleProjection(value, index, elements.length);
      }
      if (this.isString(node.expression)) return `(Js.charAt? ${this.expression(node.expression, env, lines)} ${this.numIndex(node.argumentExpression, env, lines)})`;
      if (this.isDict(node.expression)) {
        if (node.questionDotToken) throw this.t.fail(node, "`?.[]` on a record of dynamic keys is not supported yet");
        const record = this.expression(node.expression, env, lines);
        return this.bind(`Js.recGet ${record} ${this.dictKey(node.argumentExpression, env, lines)}`, lines);
      }
      if (!this.isArray(node.expression)) throw this.t.fail(node, "`[]` is only supported on arrays for now");
      if (node.questionDotToken) throw this.t.fail(node, "`?.` is not supported yet");
      const read = `Js.at_ ${this.expression(node.expression, env, lines)} ${this.numIndex(node.argumentExpression, env, lines)}`;
      // An element that may be `null` reads as `null` or, past the end, `undefined`: one missing value.
      const item = this.checker.getTypeArguments(this.checker.getApparentType(this.typeOf(node.expression)))[0];
      return item && this.nullable(item) ? `(${read}).join` : `(${read})`;
    }
    if (ts.isNonNullExpression(node)) return this.nonNull(node, env, lines);
    if (ts.isAwaitExpression(node)) return this.awaiting(node, env, lines);
    if (ts.isYieldExpression(node)) return this.yielding(node, env, lines);
    if (ts.isNewExpression(node)) {
      const found = this.t.taggedErrorOfType(this.typeOf(node));
      if (found) {
        // `new E({…})` of a `TaggedError` class is its record value; `Js.Eff.fail` wraps it.
        this.t.declareTaggedError(found.decl, this.typeOf(node), node);
        const entry = this.t.taggedErrors.get(found.decl);
        const parts = this.t.errorParts(node, entry, this, env, lines);
        return `(⟨${leanString(entry.tag)}${parts.length ? `, ${parts.join(", ")}` : ""}⟩ : _root_.${entry.lean})`;
      }
    }
    if (ts.isCallExpression(node)) return this.call(node, env, lines);
    if (ts.isConditionalExpression(node)) return this.ternary(node, env, lines);
    if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.QuestionQuestionToken) return this.nullish(node, env, lines);
    if (ts.isSatisfiesExpression(node) || ts.isAsExpression(node)) {
      if (ts.isAsExpression(node) && ts.isConstTypeReference(node.type)) return this.expression(node.expression, env, lines);
      const caught = ts.isAsExpression(node) && this.caughtVariable(node);
      if (caught && env.get(this.symbol(caught))?.exn) return env.get(this.symbol(caught)).lean;
      // `e as T` and `e satisfies T` are accepted exactly where an implicit
      // conversion to `T` already is: the model either proves the value has
      // `T`'s shape (a literal union `T` it can't tell from `number` is one),
      // or checks it at the value (`x as number` on `number | undefined`
      // unwraps, like `x!`).
      const operand = unwrap(node.expression);
      const asserted = this.checker.getTypeFromTypeNode(node.type);
      // A literal keeps only the fields it writes — `({x: 1} as {x, y}).y` is
      // `undefined` in JavaScript but has no value in the asserted shape. An
      // array or `new` operand is emitted under the asserted type, which must
      // therefore be a collection — `new Set([1]) as {size: number}` is
      // assignable but has no collection shape to model.
      // (`satisfies` can't reach this: the literal has to have the type already.)
      if (ts.isObjectLiteralExpression(operand) || ts.isArrayLiteralExpression(operand) || ts.isNewExpression(operand)) {
        const unwrapped = this.nullable(asserted) ? this.checker.getNonNullableType(asserted) : asserted;
        const shaped = ts.isObjectLiteralExpression(operand) || this.checker.isArrayType(unwrapped)
          || this.checker.isTupleType(unwrapped) || Boolean(this.t.collection(unwrapped));
        if (!shaped || !this.checker.isTypeAssignableTo(this.typeOf(operand), asserted)) {
          throw this.t.fail(node, "a type assertion on a literal is not supported yet");
        }
      }
      // `none` stands for one nullish value; an assertion that drops or swaps
      // it — `x as number | null` on `x: number | undefined` — would read
      // `undefined` as `null`. `| null | undefined` is safe to add: a strict
      // `=== null`/`=== undefined` on it is refused elsewhere already.
      const fromKinds = this.nothing(this.typeOf(operand));
      const toKinds = this.nothing(asserted);
      if (fromKinds && toKinds && toKinds !== "both" && fromKinds !== toKinds) {
        throw this.t.fail(node, "a type assertion can't trade `null` for `undefined` or the other way");
      }
      return this.convert(node.expression, asserted, env, lines);
    }
    if (ts.isStringLiteralLike(node)) return this.text(node.text);
    if (ts.isTemplateExpression(node)) return this.template(node, env, lines);
    if (ts.isNewExpression(node) && this.isCollection(node)) return this.newCollection(node, this.typeOf(node), env, lines);
    if (ts.isNewExpression(node) && bignumberCtorOf(ts, this.checker, node.expression)) return this.newBignumber(node, env, lines);
    if (ts.isPrefixUnaryExpression(node)) {
      if (node.operator === ts.SyntaxKind.ExclamationToken) return `(decide (${this.condition(node, env, lines)}))`;
      if (node.operator === ts.SyntaxKind.MinusToken) {
        const literal = this.t.literal(node);
        if (literal !== undefined) return this.t.number(literal, node);
        if (this.isBigInt(node.operand)) return `(-${this.expression(node.operand, env, lines)})`;
        return this.bind(`Js.${this.t.doubles ? "Dbl." : ""}neg ${this.numeric(node.operand, env, lines)}`, lines);
      }
      throw this.t.fail(node, "this operator is not supported");
    }
    if (ts.isBinaryExpression(node)) {
      const op = node.operatorToken.kind;
      if (ARITHMETIC[op]) return this.arithmetic(op, node.left, this.operand(node.left, env, lines), node.right, env, lines);
      if (this.isChoice(node)) return this.choice(node, env, lines);
      return `(decide (${this.condition(node, env, lines)}))`;
    }
    throw this.t.fail(node, `\`${ts.SyntaxKind[node.kind]}\` is not supported yet`);
  }

  isChoice(node) {
    if (!ts.isBinaryExpression(node)) return false;
    const op = node.operatorToken.kind;
    return (op === ts.SyntaxKind.AmpersandAmpersandToken || op === ts.SyntaxKind.BarBarToken) && !(this.isBoolean(node.left) && this.isBoolean(node.right));
  }

  // `a || b` and `a && b` as values: the result is one side or the other.
  choice(node, env, lines, target) {
    const type = target ?? this.typeOf(node);
    const and = node.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken;
    const left = unwrap(node.left);
    const leftValue = branchEnv => {
      const inner = [];
      const value = this.wrapIf(type, this.expression(left, branchEnv, inner), left);
      return [...inner, `Result.ok ${value}`];
    };
    const rightValue = branchEnv => {
      const inner = [];
      const value = this.convert(node.right, type, branchEnv, inner);
      return [...inner, `Result.ok ${value}`];
    };
    const fresh = this.fresh();
    const narrowed = this.narrowing(left, env);
    const falsy = this.nullable(this.typeOf(left)) ? () => ["Result.ok none"] : leftValue;
    if (narrowed) {
      const arms = narrowed((onPath, next) => (and ? (onPath ? rightValue(next) : falsy(next)) : (onPath ? leftValue(next) : rightValue(next))));
      lines.push(`let ${fresh} ← do`, ...this.indent(arms));
      return fresh;
    }
    // The test and the result both read the left side, so it must be safe to read twice.
    if (!ts.isIdentifier(left) && !this.isFieldPath(left)) return this.choiceOfValue(node, type, env, lines);
    if (this.nullable(this.typeOf(left))) throw this.t.fail(node, "this `&&` or `||` is not supported here yet");
    const test = this.condition(left, env, lines);
    const [whenTrue, whenFalse] = and ? [rightValue(env), leftValue(env)] : [leftValue(env), rightValue(env)];
    lines.push(`let ${fresh} ← if ${test} then`, ...this.indent(this.indent(whenTrue)), "  else", ...this.indent(this.indent(whenFalse)));
    return fresh;
  }

  // `a || b` and `a && b` where `a` is a call, an index or another expression. It runs once,
  // is named, and then the name is tested and returned like a variable.
  choiceOfValue(node, type, env, lines) {
    const and = node.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken;
    const left = unwrap(node.left);
    const leftType = this.typeOf(left);
    const named = this.expression(left, env, lines);
    const value = /^[\w«»']+$/.test(named) ? named : this.bind(`Result.ok ${named}`, lines);
    const rightValue = branchEnv => {
      const inner = [];
      const result = this.convert(node.right, type, branchEnv, inner);
      return [...inner, `Result.ok ${result}`];
    };
    const fresh = this.fresh();
    if (this.nullable(leftType)) {
      if (and) throw this.t.fail(node, "`&&` on a value that may be `null` or `undefined` is not supported here yet");
      const inner = this.checker.getNonNullableType(leftType);
      const unwrapped = this.fresh();
      const kept = [`let ${unwrapped} ← Js.unwrap ${value}`, `Result.ok ${this.wrapIf(type, unwrapped, left)}`];
      lines.push(`let ${fresh} ← if ${this.present(value, inner, left)} then`, ...this.indent(this.indent(kept)),
        "  else", ...this.indent(this.indent(rightValue(env))));
      return fresh;
    }
    const test = this.truthiness(value, leftType, left);
    const kept = [`Result.ok ${this.wrapIf(type, value, left)}`];
    const [whenTrue, whenFalse] = and ? [rightValue(env), kept] : [kept, rightValue(env)];
    lines.push(`let ${fresh} ← if ${test} then`, ...this.indent(this.indent(whenTrue)), "  else", ...this.indent(this.indent(whenFalse)));
    return fresh;
  }

  // Whether a named value of this type counts as true.
  truthiness(value, type, node) {
    if (this.isTupleType(type)) throw this.t.fail(node, "this value is always truthy, so the test does nothing");
    const lean = this.leanOf(type, node);
    if (lean === "Js.Str") return `${value} ≠ []`;
    if (lean === "Js.Num") return `${value}.val ≠ 0`; // NaN never reaches here
    if (lean === "Js.Dbl") return `Js.Dbl.truthy (some ${value}) = true`;
    if (lean === "Int") return `${value} ≠ 0`;
    if (lean === "Bool") return `${value} = true`;
    if (this.alwaysTruthy(type, node)) throw this.t.fail(node, "this value is always truthy, so the test does nothing");
    throw this.t.fail(node, "truthiness of this type is not supported yet");
  }

  operand(node, env, lines) {
    if (this.isBigInt(node) || this.isString(node)) return this.expression(node, env, lines);
    return this.numeric(node, env, lines);
  }

  arithmetic(op, leftNode, left, rightNode, env, lines) {
    if (this.isString(leftNode)) {
      if (op !== ts.SyntaxKind.PlusToken || rightNode === ONE || !this.isString(rightNode)) throw this.t.fail(leftNode, "`+` between a string and another type is not supported");
      return `(${left} ++ ${this.expression(rightNode, env, lines)})`;
    }
    const bigint = this.isBigInt(leftNode);
    if (rightNode !== ONE && bigint !== this.isBigInt(rightNode)) throw this.t.fail(rightNode, "mixing `number` and `bigint`");
    const right = rightNode === ONE ? (bigint ? "(1 : Int)" : this.t.number(1, leftNode)) : this.operand(rightNode, env, lines);
    if (!bigint) return this.bind(`Js.${this.t.doubles ? "Dbl." : ""}${ARITHMETIC[op]} ${left} ${right}`, lines);
    if (op === ts.SyntaxKind.SlashToken) return this.bind(`Js.bdiv ${left} ${right}`, lines);
    if (op === ts.SyntaxKind.PercentToken) return this.bind(`Js.brem ${left} ${right}`, lines);
    const symbol = { [ts.SyntaxKind.PlusToken]: "+", [ts.SyntaxKind.MinusToken]: "-", [ts.SyntaxKind.AsteriskToken]: "*" }[op];
    return `(${left} ${symbol} ${right})`;
  }

  bind(text, lines) {
    const fresh = this.fresh();
    lines.push(`let ${fresh} ← ${text}`);
    return fresh;
  }

  // True when this safe-integer expression can never evaluate to `-0`: a
  // literal, a `number` parameter (a `-0` there is a translator bug), or
  // `+`/`-` of such values — x + y is `-0` only when both are. `-0`
  // producers are `*`, `/`, `%`, unary `-` and round/ceil/trunc on a
  // negative; anything else is assumed unsafe.
  // A numeric literal or unary minus on one, as a JavaScript `number`;
  // `undefined` for anything else.
  literalNumber(node) {
    node = unwrap(node);
    if (ts.isNumericLiteral(node)) return Number(node.text.replaceAll("_", ""));
    if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.MinusToken &&
        ts.isNumericLiteral(unwrap(node.operand))) return -Number(unwrap(node.operand).text.replaceAll("_", ""));
    return undefined;
  }

  cannotBeNegZero(node, depth = 0, params = null) {
    if (depth > 8) return false;
    node = unwrap(node);
    if (ts.isNumericLiteral(node)) return true;
    if (ts.isPrefixUnaryExpression(node)) return false;
    if (ts.isBinaryExpression(node)) {
      // Literal arithmetic is folded: `-0` is produced exactly when JavaScript
      // says so (`0 * -1` is `-0`; `0 * 1` and `0 % 1` are `+0`).
      const left = this.literalNumber(node.left), right = this.literalNumber(node.right);
      if (left !== undefined && right !== undefined) {
        const k = node.operatorToken.kind;
        const value =
          k === ts.SyntaxKind.PlusToken ? left + right :
          k === ts.SyntaxKind.MinusToken ? left - right :
          k === ts.SyntaxKind.AsteriskToken ? left * right :
          k === ts.SyntaxKind.SlashToken ? left / right :
          k === ts.SyntaxKind.PercentToken ? left % right : undefined;
        return value !== undefined && !Number.isNaN(value) && !Object.is(value, -0);
      }
      if (node.operatorToken.kind !== ts.SyntaxKind.PlusToken && node.operatorToken.kind !== ts.SyntaxKind.MinusToken) return false;
      return this.cannotBeNegZero(node.left, depth + 1, params) && this.cannotBeNegZero(node.right, depth + 1, params);
    }
    if (ts.isConditionalExpression(node)) {
      return this.cannotBeNegZero(node.whenTrue, depth + 1, params) && this.cannotBeNegZero(node.whenFalse, depth + 1, params);
    }
    if (ts.isIdentifier(node)) {
      const declaration = this.symbol(node)?.valueDeclaration;
      if (!declaration) return false;
      if (ts.isParameter(declaration)) {
        // A parameter returned to the caller carries the argument's value: it is
        // `-0`-safe exactly when this call's argument is.
        if (params?.has(declaration)) return this.cannotBeNegZero(params.get(declaration), depth + 1);
        return this.isNumber(node);
      }
      if (ts.isVariableDeclaration(declaration) && declaration.initializer && this.isModuleLevel(declaration)) {
        return this.cannotBeNegZero(declaration.initializer, depth + 1);
      }
      return false;
    }
    if (ts.isCallExpression(node)) {
      const declaration = this.symbol(node.expression)?.valueDeclaration;
      if (!declaration || !ts.isFunctionDeclaration(declaration) || !declaration.body) return false;
      const argumentsOf = new Map();
      declaration.parameters.forEach((parameter, index) => {
        if (node.arguments[index]) argumentsOf.set(parameter, node.arguments[index]);
      });
      let safe = true;
      const visit = (inner) => {
        if (ts.isReturnStatement(inner) && inner.expression &&
            !this.cannotBeNegZero(inner.expression, depth + 1, argumentsOf)) safe = false;
        ts.forEachChild(inner, visit);
      };
      visit(declaration.body);
      return safe;
    }
    return false;
  }

  numeric(node, env, lines) {
    if (!this.isNumber(node)) throw this.t.fail(node, "only `number` operands are supported here");
    return this.expression(node, env, lines);
  }

  // A number that must be an exact integer (an index, a count, a length): on
  // doubles this retypes through `Js.Dbl.numOf`, which fails otherwise.
  numIndex(node, env, lines) {
    const value = this.numeric(node, env, lines);
    return this.t.doubles ? this.bind(`Js.Dbl.numOf ${value}`, lines) : value;
  }

  // A double, as its `Core.F64` (for comparisons).
  fOf(node, env, lines) {
    const literal = this.t.literal(node);
    if (literal !== undefined) return `(Js.Dbl.lit ${bitsOf(literal)}).f`;
    return `(${this.numeric(node, env, lines)}).f`;
  }

  // A string literal, as code units when it can't be written in Lean source.
  text(value) {
    return leanString(value);
  }

  template(node, env, lines) {
    const parts = [this.text(node.head.text)];
    for (const span of node.templateSpans) {
      parts.push(this.toText(span.expression, env, lines), this.text(span.literal.text));
    }
    return `(${parts.join(" ++ ")})`;
  }

  // How a value prints inside a template.
  toText(node, env, lines) {
    const caught = this.caughtVariable(node);
    if (caught && env.get(this.symbol(caught))?.exn) return `(Js.Exn.show ${env.get(this.symbol(caught)).lean})`;
    const type = this.typeOf(node);
    const missing = this.nothing(type);
    if (missing === "both") throw this.t.fail(node, "a value that may be `null` or `undefined` can't go in a template, because it isn't known which word prints");
    const show = this.printer(this.checker.getNonNullableType(this.storedType(node)), type, node);
    const value = this.expression(node, env, lines);
    if (missing) return `(Js.show${missing === "null" ? "Null" : "Undef"} ${show ?? "id"} ${value})`;
    return show ? `(${show} ${value})` : value;
  }

  // The Lean function that prints a value of `stored`, or nothing for a string.
  // `type` is what the value narrowed to, which can be a union of literals.
  printer(stored, type, node) {
    const lean = this.leanOf(stored, node);
    if (lean?.startsWith("_root_.") && this.t.shape(stored)?.kind === "enum") return `${lean}.toJsStr`;
    const plain = this.leanOf(this.checker.getNonNullableType(type), node);
    switch (plain) {
      case "Js.Str": return undefined;
      case "Js.Dbl": throw this.t.fail(node, "a double can't be printed yet — format it in the host, or compare against an exact value");
      case "Js.Num": return "Js.numStr";
      case "Int": return "Js.intStr";
      case "Bool": return "Js.boolStr";
      default: throw this.t.fail(node, "only strings, numbers, booleans and their optional forms can go in a template for now");
    }
  }

  identifier(node, env) {
    if (node.text === "undefined") return "()";
    if (this.t.doubles && (node.text === "NaN" || node.text === "Infinity")) {
      const declaration = this.symbol(node)?.valueDeclaration;
      if (!declaration || this.t.program.isSourceFileDefaultLibrary(declaration.getSourceFile())) {
        return `(Js.Dbl.lit ${bitsOf(node.text === "NaN" ? NaN : Infinity)})`;
      }
    }
    const symbol = this.symbol(node);
    const declaration = symbol?.valueDeclaration;
    if (!declaration) throw this.t.fail(node, `\`${node.text}\` is not declared in the translated code`);
    if (ts.isEnumDeclaration(declaration)) throw this.t.fail(node, "an `enum` is only supported through its members (`E.Member`), not as an object");
    if (this.t.unknownParams.has(symbol)) {
      throw this.t.fail(node, "an `unknown` value is only read by `typeof`, `instanceof` a built-in class, a `null`/`undefined` test, or passed on as `unknown`");
    }
    if (this.isModuleLevel(declaration)) {
      const constant = this.t.declareConstant(declaration);
      if (constant.dbl !== undefined && Boolean(constant.dbl) !== Boolean(this.t.doubles)) {
        if (!constant.dbl) {
          if (constant.pure) return `(Js.Dbl.lit ${bitsOf(constant.value)})`;
          try {
            return this.bind(`_root_.${this.t.declareConstantDbl(declaration)}`, this.lines);
          } catch (error) {
            // What double code can't re-evaluate is lifted from the integer
            // result instead — exact, but the bridge won't prove it.
            if (!(error instanceof Unsupported)) throw error;
            if (constant.leanType === "Js.Num") {
              // An expression that can never be `-0` lifts plainly; the rest go
              // through `ofNumNe`, which refuses `0` at runtime.
              const lift = declaration.initializer && this.cannotBeNegZero(declaration.initializer) ? "Js.Dbl.ofNumR" : "Js.Dbl.ofNumNe";
              return this.bind(`${lift} _root_.${constant.lean}`, this.lines);
            }
            throw error;
          }
        }
        throw this.t.fail(node, `the constant \`${declaration.name.text}\` is ${constant.dbl ? "a double" : "an integer"}, but this function works on ${this.t.doubles ? "doubles" : "safe integers"} — declare it with the same numbers`);
      }
      return constant.pure ? `_root_.${constant.lean}` : this.bind(`_root_.${constant.lean}`, this.lines);
    }
    if (ts.isFunctionDeclaration(declaration)) throw this.t.fail(node, "functions as values are not supported yet");
    // A nullable variable read as non-null relies on narrowing the translator
    // didn't follow; the value would have the wrong Lean type.
    if (this.nullable(this.declaredType(symbol, node)) && !this.nullable(this.typeOf(node)) && !env.get(symbol)?.present) {
      throw this.t.fail(node, "this kind of null check is not supported yet");
    }
    return this.current(symbol, env);
  }

  // `E.Member` of a numeric `enum` declared in the translated code is the number
  // the compiler gives that member: TypeScript refuses writes to it, and the
  // translator refuses code with compiler errors, so it is a constant. A string
  // member, a computed one or an enum from outside the package is refused.
  enumMember(node) {
    const object = unwrap(node.expression);
    if (!ts.isIdentifier(object)) return undefined;
    let symbol = this.checker.getSymbolAtLocation(object);
    if (symbol && symbol.flags & ts.SymbolFlags.Alias) symbol = this.checker.getAliasedSymbol(symbol);
    if (!symbol || !(symbol.flags & ts.SymbolFlags.Enum)) return undefined;
    const declarations = (symbol.declarations ?? []).filter(ts.isEnumDeclaration);
    for (const declaration of declarations) {
      this.t.checkFile(declaration.getSourceFile());
      if (declaration.getSourceFile().isDeclarationFile || ts.getCombinedModifierFlags(declaration) & ts.ModifierFlags.Ambient) {
        throw this.t.fail(node, "an `enum` declared with `declare` has no values the translator can read");
      }
    }
    const memberSymbol = this.checker.getSymbolAtLocation(node.name);
    const memberDeclaration = memberSymbol?.valueDeclaration;
    if (!memberDeclaration || !ts.isEnumMember(memberDeclaration)) throw this.t.fail(node, `\`${node.name.text}\` is not a member of this \`enum\``);
    const value = this.checker.getConstantValue(memberDeclaration);
    if (typeof value === "string") throw this.t.fail(node, "string `enum` members are not supported yet");
    if (typeof value !== "number") throw this.t.fail(node, "an `enum` member whose value is computed is not supported");
    return this.t.number(value, node);
  }

  isModuleLevel(declaration) {
    let node = declaration;
    while (node && !ts.isFunctionLike(node) && !ts.isSourceFile(node)) node = node.parent;
    return ts.isSourceFile(node);
  }

  property(node, env, lines) {
    const object = unwrap(node.expression);
    this.refuseCut(node, object);
    const member = this.enumMember(node);
    if (member !== undefined) return member;
    const known = env.get(this.fieldKey(node));
    if (known) return known.lean;
    const caught = this.caughtVariable(object);
    if (caught && env.get(this.symbol(caught))?.exn) {
      if (node.name.text !== "message" && node.name.text !== "name") throw this.t.fail(node, `\`.${node.name.text}\` of a caught error is not supported; only \`message\` and \`name\` are`);
      return `${env.get(this.symbol(caught)).lean}.${name(node.name.text)}`;
    }
    if (ts.isIdentifier(object) && object.text === "Number" && !this.isLocal(object)) {
      if (node.name.text === "MAX_SAFE_INTEGER") return this.t.number(Number.MAX_SAFE_INTEGER, node);
      if (node.name.text === "MIN_SAFE_INTEGER") return this.t.number(Number.MIN_SAFE_INTEGER, node);
      if (this.t.doubles) {
        const special = { POSITIVE_INFINITY: Infinity, NEGATIVE_INFINITY: -Infinity, NaN, MAX_VALUE: Number.MAX_VALUE, MIN_VALUE: Number.MIN_VALUE, EPSILON: Number.EPSILON }[node.name.text];
        if (special !== undefined) return `(Js.Dbl.lit ${bitsOf(special)})`;
      }
      throw this.t.fail(node, `\`Number.${node.name.text}\` is not supported`);
    }
    const state = ts.isIdentifier(object) ? env.get(this.symbol(object)) : undefined;
    if (state?.bound) {
      const bound = state.bound.get(node.name.text);
      if (!bound) throw this.t.fail(node, "this field isn't available in this case");
      return bound;
    }
    if ((node.questionDotToken || ts.isOptionalChain(node)) && this.nullable(this.typeOf(object))) return this.optionalField(node, object, env, lines);
    if (this.nullable(this.typeOf(object))) {
      // Compiled without index checks: a missing object stops the model.
      const value = this.expression(object, env, lines);
      const bare = this.checker.getNonNullableType(this.typeOf(object));
      const unwrapped = this.bind(`Js.unwrap ${value}`, lines);
      if (node.name.text === "length" && (bare.flags & ts.TypeFlags.StringLike || this.checker.isArrayType(bare))) return this.bind(`Js.${this.t.doubles ? "Dbl." : ""}len ${unwrapped}`, lines);
      if (node.name.text === "length" && this.checker.isTupleType(bare)) return this.t.number(this.t.fixedTuple(bare, object).length, node);
      return `${unwrapped}.${name(node.name.text)}`;
    }
    if (this.checker.isTupleType(this.typeOf(object))) {
      const elements = this.t.fixedTuple(this.typeOf(object), object);
      if (node.name.text === "length") {
        this.expression(object, env, lines);
        return this.t.number(elements.length, node);
      }
      throw this.t.fail(node, `\`.${node.name.text}\` is not supported on tuples yet`);
    }
    if (this.isString(object) && node.name.text === "length") return this.bind(`Js.${this.t.doubles ? "Dbl." : ""}len ${this.expression(object, env, lines)}`, lines);
    if (this.isCollection(object) && node.name.text === "size") return this.bind(`Js.${this.t.doubles ? "Dbl." : ""}len ${this.expression(object, env, lines)}`, lines);
    if (this.isArray(object) && node.name.text === "length") return this.bind(`Js.${this.t.doubles ? "Dbl." : ""}len ${this.expression(object, env, lines)}`, lines);
    if (this.isArray(object)) throw this.t.fail(node, `\`.${node.name.text}\` is not supported on arrays yet`);
    const type = this.typeOf(object);
    this.refuseHandle(object, node);
    if (type.isUnion()) throw this.t.fail(node, "reading a field of a union outside a `switch` is not supported yet");
    const owner = this.checker.getApparentType(type);
    if (this.isDict(object)) return this.bind(`Js.recGet ${this.expression(object, env, lines)} ${this.text(node.name.text)}`, lines);
    if (!this.checker.getPropertyOfType(owner, node.name.text) && this.checker.getIndexInfosOfType(owner).length) {
      throw this.t.fail(node, `\`.${node.name.text}\` is read through an index signature, which is not supported yet`);
    }
    const read = `${this.expression(object, env, lines)}.${name(node.name.text)}`;
    // tsc narrowed the field here, as in `o.x !== null && o.x > 1`, but the record still holds an Option.
    const field = this.checker.getPropertyOfType(this.checker.getApparentType(type), node.name.text);
    if (field && this.nullable(this.checker.getTypeOfSymbol(field)) && !this.nullable(this.typeOf(node))) return this.bind(`Js.unwrap ${read}`, lines);
    return read;
  }

  // A field that holds a recursive type is a handle in the model, so it can be tested for presence and
  // its length read, and nothing more: any other use would treat a handle as the record it stands for.
  refuseCut(node, object, name = node.name.text) {
    const field = this.checker.getPropertyOfType(this.checker.getApparentType(this.typeOf(object)), name)?.valueDeclaration;
    if (!field || !this.t.cutFields.has(field)) return;
    let use = node;
    while (ts.isParenthesizedExpression(use.parent) || ts.isNonNullExpression(use.parent)) use = use.parent;
    const parent = use.parent;
    const nothing = other => other.kind === ts.SyntaxKind.NullKeyword || (ts.isIdentifier(other) && other.text === "undefined");
    const ok = (ts.isBinaryExpression(parent) && [ts.SyntaxKind.EqualsEqualsEqualsToken, ts.SyntaxKind.ExclamationEqualsEqualsToken, ts.SyntaxKind.EqualsEqualsToken, ts.SyntaxKind.ExclamationEqualsToken].includes(parent.operatorToken.kind)
        && nothing(unwrap(parent.left === use ? parent.right : parent.left)))
      || (ts.isPrefixUnaryExpression(parent) && parent.operator === ts.SyntaxKind.ExclamationToken)
      || ((ts.isIfStatement(parent) || ts.isConditionalExpression(parent)) && (ts.isIfStatement(parent) ? parent.expression : parent.condition) === use)
      || (ts.isPropertyAccessExpression(parent) && parent.expression === use && parent.name.text === "length");
    if (!ok) {
      throw this.t.fail(node, `\`.${name}\` holds a value of the type it sits in, which the model cuts to an opaque handle: only whether it is present (\`!== null\`) or its length can be read`);
    }
  }

  // A value of a class or library type is opaque: the only things that can be done with it are to pass it
  // around and to call a method listed under `effects`.
  refuseHandle(object, node) {
    const type = this.checker.getNonNullableType(this.typeOf(object));
    const owner = type.flags & ts.TypeFlags.Object && this.t.handlesAllowed() ? this.t.handleOf(type) : undefined;
    if (owner) {
      throw this.t.fail(node, `\`${node.name?.text ?? node.getText()}\` is read from a \`${owner}\`, whose fields and methods can't be read: values of class and library types are opaque handles. `
        + "Only an `effects` entry of the `method` form (`Class#method`) can call one");
    }
  }

  optionalField(node, object, env, lines) {
    this.refuseHandle(object, node);
    if (!this.nullable(this.typeOf(object))) return this.expression(ts.factory.createPropertyAccessExpression(object, node.name), env, lines);
    const value = this.expression(object, env, lines);
    const field = name(node.name.text);
    const inner = this.checker.getNonNullableType(this.typeOf(object));
    const property = this.checker.getPropertyOfType(inner, node.name.text);
    const array = this.checker.isArrayType(inner) || inner.flags & ts.TypeFlags.StringLike;
    if (array && node.name.text === "length") {
      const fresh = this.fresh();
      lines.push(`let ${fresh} ← match ${value} with`, "  | some item => do", "    let size ← Js.len item", "    Result.ok (some size)",
        "  | none => Result.ok none");
      return fresh;
    }
    const declaration = property?.valueDeclaration;
    if (!declaration || array || this.t.program.isSourceFileDefaultLibrary(declaration.getSourceFile())) {
      throw this.t.fail(node, "`?.` is only supported on fields for now");
    }
    const slot = this.checker.getTypeOfSymbolAtLocation(property, property.valueDeclaration);
    const flat = this.nullable(slot) || property.flags & ts.SymbolFlags.Optional;
    return flat ? `(Option.bind ${value} (fun item => item.${field}))` : `(Option.map (fun item => item.${field}) ${value})`;
  }

  // `a ?? b`: `b` only runs when `a` is null or undefined.
  nullish(node, env, lines, target) {
    // A left side that can't be missing (`s ?? fb`, `t?.trim() ?? fb` with a
    // non-nullable `t`) is no Option — the fallback is dead code, emit `a`.
    // `xs[i]` and `r.foo`/`r.id` on an index signature are exceptions: their
    // type is `T`, but the emitted `Js.at_`/`Js.recGet` read is still an
    // Option — the key may be absent.
    const lhs = unwrap(node.left);
    const readMayMiss = ts.isElementAccessExpression(lhs)
      || (ts.isPropertyAccessExpression(lhs) && this.isDict(lhs.expression));
    if (!this.nullable(this.typeOf(node.left)) && !readMayMiss) {
      return this.convert(node.left, target ?? this.typeOf(node), env, lines);
    }
    const left = this.expression(node.left, env, lines);
    const type = target ?? this.typeOf(node);
    const inner = [];
    const fallback = this.convert(node.right, type, env, inner);
    const present = this.nullable(type) ? "some value" : "value";
    const fresh = this.fresh();
    lines.push(`let ${fresh} ← match ${left} with`, `  | some value => Result.ok (${present})`, "  | none => do",
      ...inner.map(l => `    ${l}`), `    Result.ok ${fallback}`);
    return fresh;
  }

  // The `unknown` parameter `node` reads, if it is one.
  unknownSubject(node) {
    node = unwrap(node);
    if (!ts.isIdentifier(node)) return undefined;
    const symbol = this.symbol(node);
    return symbol && this.t.unknownParams.has(symbol) ? symbol : undefined;
  }

  // The built-in class `C` or `globalThis.C` names, if it is one of the classes
  // `Js.Unknown` records — and not a local or package binding of the same name.
  builtinClass(node) {
    node = unwrap(node);
    let named = node;
    if (ts.isPropertyAccessExpression(node)) {
      const object = unwrap(node.expression);
      if (!ts.isIdentifier(object) || object.text !== "globalThis") return undefined;
      const holder = this.checker.getSymbolAtLocation(object);
      if (holder?.valueDeclaration && !this.t.program.isSourceFileDefaultLibrary(holder.valueDeclaration.getSourceFile())) return undefined;
      named = node.name;
    } else if (!ts.isIdentifier(node)) return undefined;
    if (!UNKNOWN_CLASSES.includes(named.text)) return undefined;
    const declaration = this.checker.getSymbolAtLocation(named)?.valueDeclaration;
    if (!declaration || !this.t.program.isSourceFileDefaultLibrary(declaration.getSourceFile())) return undefined;
    return named.text;
  }

  // A type test on an `unknown` parameter: `typeof v === "…"`, `v instanceof C`
  // for a built-in class, `v === null`, `v === undefined`, `v == null`, and their
  // negations. Anything else that reads the parameter is refused by `identifier`.
  unknownTest(node, env) {
    const op = node.operatorToken.kind, K = ts.SyntaxKind;
    const left = unwrap(node.left), right = unwrap(node.right);
    if (op === K.InstanceOfKeyword) {
      const subject = this.unknownSubject(left);
      if (!subject) return undefined;
      const cls = this.builtinClass(right);
      if (!cls) throw this.t.fail(node, `\`instanceof\` on an \`unknown\` value is only supported with a built-in class (${UNKNOWN_CLASSES.slice(0, 4).map(c => `\`${c}\``).join(", ")}, …)`);
      return `Js.Unknown.instOf ${this.current(subject, env)} ${JSON.stringify(cls)} = true`;
    }
    const strict = op === K.EqualsEqualsEqualsToken || op === K.ExclamationEqualsEqualsToken;
    const loose = op === K.EqualsEqualsToken || op === K.ExclamationEqualsToken;
    if (!strict && !loose) return undefined;
    const negate = op === K.ExclamationEqualsEqualsToken || op === K.ExclamationEqualsToken;
    const wrap = test => negate ? `¬(${test})` : test;
    const typeOf = ts.isTypeOfExpression(left) ? left : ts.isTypeOfExpression(right) ? right : undefined;
    if (typeOf) {
      const subject = this.unknownSubject(typeOf.expression);
      if (!subject) return undefined;
      const literal = typeOf === left ? right : left;
      if (!strict || !ts.isStringLiteralLike(literal)) {
        throw this.t.fail(node, "`typeof` on an `unknown` value is only supported compared with `===` or `!==` to a string literal");
      }
      return wrap(`Js.Unknown.typeOf ${this.current(subject, env)} = ${this.text(literal.text)}`);
    }
    const subject = this.unknownSubject(left) ?? this.unknownSubject(right);
    if (!subject) return undefined;
    const other = this.unknownSubject(left) ? right : left;
    const isNull = other.kind === K.NullKeyword;
    const isUndefined = this.isUndefined(other);
    if (!isNull && !isUndefined) throw this.t.fail(node, "an `unknown` value is only compared with `null` or `undefined`");
    const value = this.current(subject, env);
    return wrap(loose ? `Js.Unknown.isNullish ${value} = true` : `Js.Unknown.${isNull ? "isNull" : "isUndef"} ${value} = true`);
  }

  isLocal(node) {
    const declaration = this.symbol(node)?.valueDeclaration;
    return Boolean(declaration) && !this.t.program.isSourceFileDefaultLibrary(declaration.getSourceFile());
  }

  nonNull(node, env, lines) {
    const inner = this.expression(node.expression, env, lines);
    return this.nullable(this.typeOf(node.expression)) ? this.bind(`Js.unwrap ${inner}`, lines) : inner;
  }

  ternary(node, env, lines, target) {
    const narrowed = this.testNarrowing(node.condition, env);
    const type = target ?? this.typeOf(node);
    const branch = (expression, branchEnv) => {
      const inner = [];
      const value = this.convert(expression, type, branchEnv, inner);
      return [...inner, `Result.ok ${value}`];
    };
    const fresh = this.fresh();
    if (narrowed) {
      const arms = narrowed((onPath, next) => branch(onPath ? node.whenTrue : node.whenFalse, next));
      lines.push(`let ${fresh} ← do`, ...this.indent(arms));
      return fresh;
    }
    const test = this.condition(node.condition, env, lines);
    lines.push(`let ${fresh} ← if ${test} then`, ...this.indent(this.indent(branch(node.whenTrue, env))),
      "  else", ...this.indent(this.indent(branch(node.whenFalse, env))));
    return fresh;
  }

  call(node, env, lines, awaited = false, wantApp = false) {
    const callee = unwrap(node.expression);
    if (node.questionDotToken) throw this.t.fail(node, "optional calls are not supported yet");
    const effMember = this.t.effectMember(callee);
    if (effMember) {
      if (awaited) throw this.t.fail(node, "`await` on an `Effect` — `yield*` it inside `Effect` code or run it at the edge");
      if (!this.effMode) throw this.t.fail(node, `\`Effect.${effMember}\` is only supported inside a function that returns an \`Effect\``);
      const term = this.eff(node, env, lines);
      return wantApp ? term : this.bind(term, lines);
    }
    // `Schema.decodeUnknownEffect(S)(input)`: a declared `decode:`/`encode:` operation.
    const schemaOp = ts.isCallExpression(callee) ? effectPackageMember(ts, this.checker, unwrap(callee.expression)) : undefined;
    if (schemaOp?.ns === "Schema" && SCHEMA_REFUSED[schemaOp.member]) throw this.t.fail(node, refuseSchemaMember(schemaOp.member));
    if (schemaOp?.ns === "Schema" && SCHEMA_OPS[schemaOp.member]) {
      if (awaited) throw this.t.fail(node, `\`await\` on an \`Effect\` — \`yield*\` \`Schema.${schemaOp.member}\` inside \`Effect\` code`);
      const term = this.schemaCall(schemaOp.member, callee, node, env, lines);
      return wantApp ? term : this.bind(term, lines);
    }
    const pkgMember = effectPackageMember(ts, this.checker, callee);
    if (pkgMember?.ns === "Option" && OPTION_MEMBERS.has(pkgMember.member)) return this.optionCall(pkgMember.member, node, env, lines);
    if (pkgMember?.ns === "Schema" && SCHEMA_REFUSED[pkgMember.member]) throw this.t.fail(node, refuseSchemaMember(pkgMember.member));
    if (pkgMember?.ns === "Schema" && SCHEMA_OPS[pkgMember.member]) {
      throw this.t.fail(node, `\`Schema.${pkgMember.member}(schema)\` must be applied to its input where it is written — \`Schema.${pkgMember.member}(schema)(input)\``);
    }
    if (pkgMember) throw this.t.fail(node, refusePackageMember(pkgMember));
    if (!wantApp && ts.isPropertyAccessExpression(callee) && callee.name.text === "pipe" && this.effMode && this.t.effectOf(this.typeOf(callee.expression), callee.expression)) {
      return this.bind(this.pipeFold(callee.expression, [...node.arguments], env, lines), lines);
    }
    if (ts.isPropertyAccessExpression(callee) && MUTATING.has(callee.name.text)
        && this.checker.isTupleType(this.typeOf(callee.expression))) {
      throw this.t.fail(node, "mutation of a fixed tuple is not supported");
    }
    if (ts.isPropertyAccessExpression(callee) && this.checker.isTupleType(this.typeOf(callee.expression))) {
      throw this.t.fail(node, `\`.${callee.name.text}\` is not supported on tuples yet`);
    }
    if (ts.isPropertyAccessExpression(callee) && ts.isIdentifier(callee.expression) && callee.expression.text === "Promise" && !this.isLocal(callee.expression)) {
      throw this.t.fail(node, `\`Promise.${callee.name.text}\` is not supported yet`);
    }
    if (ts.isPropertyAccessExpression(callee) && ["then", "catch", "finally"].includes(callee.name.text) && this.isPromise(callee.expression)) {
      throw this.t.fail(node, `\`.${callee.name.text}(...)\` on a promise is not supported yet; use \`await\``);
    }
    if (ts.isOptionalChain(node)) {
      const chained = this.optionalChain(node, env, lines);
      if (chained) return chained;
    }
    if (ts.isPropertyAccessExpression(callee) && ts.isIdentifier(callee.expression) && callee.expression.text === "Math" && !this.isLocal(callee.expression)) {
      return this.math(callee.name.text, node, env, lines);
    }
    if (ts.isPropertyAccessExpression(callee) && ts.isIdentifier(callee.expression) && callee.expression.text === "Object" && !this.isLocal(callee.expression)
      && ["keys", "values", "entries"].includes(callee.name.text)) {
      const method = callee.name.text;
      if (node.arguments.length !== 1 || !this.isDict(node.arguments[0])) {
        throw this.t.fail(node, `\`Object.${method}\` is only supported on records of dynamic keys (\`Record<string, V>\`)`);
      }
      if (method === "entries") throw this.t.fail(node, "`Object.entries` is not supported yet");
      return `(List.map Prod.${method === "keys" ? "fst" : "snd"} ${this.expression(node.arguments[0], env, lines)})`;
    }
    const dec = this.decCall(callee, node, env, lines);
    if (dec !== undefined) return dec;
    if (ts.isIdentifier(callee) && !this.isLocal(callee) && bignumberCtorOf(ts, this.checker, callee)) return this.newBignumber(node, env, lines);
    if (ts.isPropertyAccessExpression(callee) && callee.name.text === "test" && this.isRegex(callee.expression)) {
      const re = this.regex(callee.expression);
      if (re.named && re.global) throw this.t.fail(node, "`test` on a named regular expression with the flag `g` depends on its `lastIndex`");
      if (node.arguments.length !== 1 || !this.isString(node.arguments[0])) throw this.t.fail(node, "`test` is only supported with one string");
      return this.bind(`Js.reTest ${re.lean} ${re.ic} ${this.expression(node.arguments[0], env, lines)}`, lines);
    }
    const builtin = this.builtin(callee, node, env, lines);
    if (builtin) return builtin;
    if (ts.isPropertyAccessExpression(callee)) {
      // `x!?.m()`: the `!` is compile-time only — measure the receiver without
      // it, so the call goes back to the optional chain it belongs to.
      const peeled = unwrap(callee.expression);
      const recv = ts.isNonNullExpression(peeled) ? unwrap(peeled.expression) : peeled;
      if (!callee.questionDotToken || !this.nullable(this.typeOf(recv))) {
        const receiver = this.receiver(callee.expression, env, lines);
        if (receiver?.kind === "array") return this.arrayMethod(callee, node, env, lines, receiver);
        if (receiver?.kind === "string") return this.stringCall(receiver.value, callee.name.text, node, env, lines);
        if (receiver?.kind === "collection") return this.collectionMethod(callee, node, env, lines, receiver);
      }
    }
    if (ts.isIdentifier(callee) && callee.text === "String" && !this.isLocal(callee) && node.arguments.length === 1) {
      return this.toText(node.arguments[0], env, lines);
    }
    const signature = this.checker.getResolvedSignature(node);
    const effect = this.effectFor(callee, node, env);
    if (effect) {
      if (!awaited && !wantApp) throw this.t.fail(node, `\`${effect.key}\` returns a promise that is never awaited`);
      return this.effectCall(effect, signature, node, env, lines, wantApp);
    }
    if (ts.isPropertyAccessExpression(callee)) {
      const receiver = this.checker.getNonNullableType(this.typeOf(callee.expression));
      const owner = receiver.flags & ts.TypeFlags.Object && this.t.handlesAllowed() ? this.t.handleOf(receiver) : undefined;
      if (owner) throw this.t.fail(node, `\`${owner}#${callee.name.text}\` is a call on an opaque \`${owner}\` object; list it under \`effects\` as \`method: ${owner}#${callee.name.text}\``);
    }
    const outside = this.outsideName(callee);
    if (outside && this.t.assumes.has(outside)) return this.assumedCall(outside, signature, node, env, lines);
    let declaration = signature?.declaration;
    if (declaration && !ts.isFunctionDeclaration(declaration)) declaration = declaration.parent;
    declaration = this.t.implementation(this.t.resolve(declaration));
    // `const g = Effect.fn("g")(gen, …)` — the resolved signature lives in effect's
    // declaration file; the call is really to `g`.
    if ((!declaration || declaration.getSourceFile().isDeclarationFile) && ts.isIdentifier(callee)) {
      const site = this.t.resolve(this.checker.getSymbolAtLocation(callee)?.declarations?.[0]);
      if (site && this.t.effectFnOf(site)) declaration = site;
    }
    if (!declaration) {
      if (!awaited && ts.isPropertyAccessExpression(callee)) {
        const receiver = this.typeOf(callee.expression);
        if (receiver.isUnion() || this.nullable(receiver)) {
          throw this.t.fail(node, `a method call on a \`${this.checker.typeToString(receiver)}\` receiver is only supported for strings, arrays, \`Map\`/\`Set\` and string-literal unions`);
        }
      }
      throw this.t.fail(node, awaited ? "this `await` is not on an `async` function of the package or an `effects` entry"
        : "this call isn't to a function the translator can see");
    }
    if (declaration.getSourceFile().isDeclarationFile) throw this.t.fail(node, awaited
      ? "this `await` is on a function with no source in the package, and `effects` doesn't list it" : "this function has no source in the package");
    const calleeAsync = this.t.isAsync(this.t.bodyOf(declaration));
    const effRet = signature && this.t.effectOf(signature.getReturnType(), node);
    if (effRet) {
      if (awaited) throw this.t.fail(node, "`await` on an `Effect` — `yield*` it inside `Effect` code or run it at the edge");
      if (!this.effMode) throw this.t.fail(node, "this call returns an `Effect`, which only functions returning an `Effect` can use — `yield*` it inside `Effect.gen`/`Effect.fn` code");
    }
    if (calleeAsync && !awaited) throw this.t.fail(node, "an `async` function is called without `await`, so its promise would be dropped or raced");
    if (awaited && !calleeAsync) throw this.t.fail(node, "`await` on a call to a function that isn't `async`");
    if (signature?.declaration && ts.isFunctionDeclaration(signature.declaration) && signature.declaration.body
        && this.t.overloadsOf(signature.declaration).length) {
      throw this.t.fail(node, `\`${signature.declaration.name.text}\` is overloaded and this call resolves to its implementation signature, not a declared overload`);
    }
    let lean = this.t.declareFunction(declaration);
    for (const resolved of [signature?.declaration, ts.isCallExpression(callee) ? this.checker.getResolvedSignature(callee)?.declaration : undefined]) {
      if (resolved && this.t.unmodelledOverloads.has(resolved)) {
        throw this.t.fail(node, `this call resolves to an overload of \`${resolved.name.text}\` whose types aren't its implementation's, so the model doesn't cover it`);
      }
    }
    // A call the compiler resolved to a declared overload uses that overload's
    // name (`f` data-first, `f.last` data-last), not the implementation's.
    lean = this.t.overloadNames.get(signature?.declaration) ?? lean;
    // A curried data-last call `f(e…)(d)`: the outer call sees the returned
    // function's signature, so apply `f.last` to the captured arguments then
    // the data argument.
    let callArguments = [...(node.arguments ?? [])];
    let callParameters;
    if (ts.isCallExpression(callee)) {
      const innerSignature = this.checker.getResolvedSignature(callee);
      const lastName = innerSignature?.declaration && this.t.overloadNames.get(innerSignature.declaration);
      if (lastName?.endsWith(".last")) {
        lean = lastName;
        // Pad omitted optional captures so the data arguments still align with
        // their own parameters.
        callArguments = [...callee.arguments,
          ...Array(Math.max(0, innerSignature.getParameters().length - callee.arguments.length)).fill(undefined),
          ...callArguments];
        callParameters = [...innerSignature.getParameters(), ...(signature?.getParameters() ?? [])];
      }
    }
    this.t.noteAssumed(this.t.assumedBy.get(declaration) ?? []);
    if (calleeAsync || this.t.functions.get(declaration)?.effect) {
      const name = this.t.bodyOf(declaration) && declaration.name?.text;
      this.t.noteEffects(this.t.effectsBy.get(declaration) ?? [], [...this.t.argsBy.get(declaration) ?? []].map(a => `${name}: ${a}`), [...this.t.constsBy.get(declaration) ?? []]);
    }
    const fn = this.t.bodyOf(declaration);
    // An `Effect.fn` const's signature is effect's generic `(…args: Args)` — the call's
    // parameters are the generator's own.
    const fnSig = this.t.effectFnOf(declaration) && fn ? this.checker.getSignatureFromDeclaration(fn) : undefined;
    const parameters = callParameters ?? (fnSig ?? signature).getParameters();
    if (callArguments.length > parameters.length) throw this.t.fail(node, "too many arguments");
    const generic = fn.typeParameters?.length > 0;
    const pairs = [];
    const args = parameters.map((parameter, index) => {
      const site = parameter.valueDeclaration;
      // Whether the implemented parameter slot is optional is the callee's own
      // declaration's shape, not the overload signature the call resolved to.
      const fnSite = fn?.parameters[index];
      // For a curried `f.last` call the arguments map 1:1 onto `callParameters`
      // — the declared parameters of the curried signature the Lean wrapper
      // takes — so `site` is the slot the model binds the argument into.
      const optional = callParameters
        ? Boolean(site.initializer || site.questionToken)
        : Boolean(fnSite && (fnSite.initializer || fnSite.questionToken))
          || Boolean(site.initializer || site.questionToken);
      const argument = callArguments[index];
      const defaulted = Boolean(site?.initializer || (!callParameters && fnSite?.initializer));
      const declaredAt = this.checker.getTypeAtLocation(site);
      const declared = defaulted ? this.withoutUndefined(declaredAt) : declaredAt;
      if (defaulted && !declared) throw this.t.fail(site, "a defaulted parameter whose type is only `undefined` is not supported");
      const instantiated = generic ? this.checker.getTypeOfSymbolAtLocation(parameter, node) : declared;
      const slot = defaulted ? this.withoutUndefined(instantiated) : instantiated;
      if (defaulted && !slot) throw this.t.fail(site, "a defaulted parameter whose type is only `undefined` is not supported");
      if (generic) pairs.push([this.t.type(declared, site), this.t.type(slot, node)]);
      if (!argument) {
        if (!optional) throw this.t.fail(node, "a missing argument");
        return "none";
      }
      if (defaulted) {
        const unwrapped = unwrap(argument);
        const flow = this.narrowedType(argument, env);
        const admitsNull = unwrapped.kind === ts.SyntaxKind.NullKeyword || flow.flags & ts.TypeFlags.Null
          || (flow.isUnion() && flow.types.some(t => t.flags & ts.TypeFlags.Null));
        // JavaScript does not substitute the default for `null`; the outer
        // missing encoding is reserved for `undefined`, so this call is refused
        // rather than letting the two meanings share one representation.
        if (admitsNull) throw this.t.fail(node, "a `null` argument where the parameter has a default");
        if (this.isUndefined(unwrapped) || flow.flags & ts.TypeFlags.Undefined) return "none";
        const slotLean = this.t.type(slot, argument);
        if (this.typeHasUndefined(flow)) {
          const present = this.withoutUndefined(flow);
          const presentLean = present && this.t.type(present, argument);
          const source = this.expression(argument, env, lines);
          // `undefined` selects the default, so it is the outer `none`. A present
          // value is one outer `some`, plus another when the body slot itself uses
          // an option for `null`.
          if (presentLean === slotLean) return source;
          if (`(Option ${presentLean})` === slotLean) return `(Option.map (fun value => some value) ${source})`;
          throw this.t.fail(argument, "an argument that may be `undefined` can't be represented against this defaulted parameter");
        }
        const value = this.convert(argument, slot, env, lines);
        return `(some ${value})`;
      }
      // An optional `?` parameter has no observable difference between an
      // omitted argument and an explicit `undefined`. When its type also admits
      // `null`, the body uses the single nullable Option for present-vs-missing;
      // strict nullish comparisons against it are refused elsewhere.
      const collapsible = !defaulted && optional && hasNullAndUndefined(slot);
      if (collapsible && this.isUndefined(unwrap(argument))) return "none";
      const conversionSlot = collapsible ? this.withoutUndefined(slot) ?? slot : slot;
      const value = this.convert(argument, conversionSlot, env, lines);
      // `convert` already wraps `some` when the declared slot is a nullable
      // union; only a plain slot needs the wrapper added here. A literal
      // `null`/`undefined` converts to `none` — wrapping that as `some none`
      // would hide it from a defaulted parameter's own substitution.
      return optional && !this.nullable(slot) && value !== "none" ? `(some ${value})` : value;
    });
    if (generic) {
      const result = (returned, at) => this.t.type(calleeAsync ? this.t.promised(returned, at) : returned, at);
      pairs.push([result(this.checker.getReturnTypeOfSignature(this.checker.getSignatureFromDeclaration(fn)), fn), result(signature.getReturnType(), node)]);
    }
    const typeArgs = this.typeArgs(this.t.generics(fn).map(g => g.match(/^\{(\S+) :/)[1]), pairs, declaration.name?.text ?? "this function", node);
    // A function can't name itself through `_root_` while it is being defined.
    const callee_ = this.t.functions.get(declaration)?.pending ? lean : `_root_.${lean}`;
    const app = `${callee_} ${[...typeArgs, ...args].join(" ")}`;
    return wantApp ? `(${app})` : this.bind(app, lines);
  }

  // The Lean arguments for a generic callee's type parameters at this call, read off its
  // declared and instantiated types. Lean is given them by name, so it never has to infer them.
  typeArgs(params, pairs, key, node) {
    if (!params.length) return [];
    const found = new Map();
    for (const [declared, given] of pairs) {
      if (!unify(declared, given, new Set(params), found)) throw this.t.fail(node, `\`${key}\` is called at \`${given}\` where it takes \`${declared}\`, which is not supported yet`);
    }
    const missing = params.find(p => !found.has(p));
    if (missing) throw this.t.fail(node, `\`${key}\`'s type parameter \`${missing}\` can't be read off this call`);
    return params.map(p => `(${p} := ${found.get(p)})`);
  }

  arrayMethod(callee, node, env, lines, receiver = undefined) {
    const method = callee.name.text;
    if (MUTATING.has(method)) throw this.t.fail(node, `\`${method}\` is only supported as its own statement, and its result can't be used yet`);
    const list = receiver ? receiver.value : this.expression(callee.expression, env, lines);
    const args = node.arguments;
    const item = this.checker.getTypeArguments(this.checker.getApparentType(receiver ? receiver.type : this.typeOf(callee.expression)))[0];
    const comparable = () => {
      if (args.length !== 1) throw this.t.fail(node, `\`${method}\` with a start index is not supported yet`);
      if (this.t.mayBeObject(item)) throw this.t.fail(node, `\`${method}\` on objects compares identity, which is not supported${item.flags & ts.TypeFlags.TypeParameter ? "; a type parameter could be an object" : ""}`);
      const conflates = item.isUnion() && item.types.some(u => u.flags & ts.TypeFlags.Null)
        && item.types.some(u => u.flags & ts.TypeFlags.Undefined);
      if (conflates && this.isNull(unwrap(args[0]))) {
        throw this.t.fail(node, `\`${method}\` can't tell \`null\` from \`undefined\` in this array's type — compare with \`===\` in a loop`);
      }
    };
    switch (method) {
      case "includes":
        comparable();
        if (this.t.doubles && (item.flags & ts.TypeFlags.NumberLike || (item.isUnion() && item.types.some(u => u.flags & ts.TypeFlags.NumberLike)))) {
          throw this.t.fail(node, "`includes` on doubles isn't bridged yet — write the loop, or keep the list integers");
        }
        return `(Js.includes ${list} ${this.convert(args[0], item, env, lines)})`;
      case "indexOf": comparable(); if (this.t.doubles) throw this.t.fail(node, "`indexOf` on doubles isn't bridged yet — write the loop, or keep the index an integer"); return this.bind(`Js.indexOf ${list} ${this.convert(args[0], item, env, lines)}`, lines);
      case "lastIndexOf":
        if (args.length !== 1) throw this.t.fail(node, "`lastIndexOf` with a start index is not supported yet");
        comparable(); if (this.t.doubles) throw this.t.fail(node, "`lastIndexOf` on doubles isn't bridged yet — write the loop, or keep the index an integer"); return this.bind(`Js.lastIndexOf ${list} ${this.convert(args[0], item, env, lines)}`, lines);
      case "at":
        if (args.length !== 1) throw this.t.fail(node, "`at` takes one index");
        if (this.nullable(item)) throw this.t.fail(node, "`at` on an array that may hold `null` or `undefined` is not supported yet");
        return `(Js.atRel ${list} ${this.numIndex(args[0], env, lines)})`;
      case "flat":
        if (args.length) throw this.t.fail(node, "only `flat()` without a depth is supported");
        if (!this.checker.isArrayType(item)) throw this.t.fail(node, "`flat` is only supported on an array of arrays");
        return `(Js.flat ${list})`;
      case "flatMap": {
        const fn = this.checker.getSignaturesOfType(this.typeOf(args[0] ?? node), ts.SignatureKind.Call)[0];
        if (!fn || !this.checker.isArrayType(fn.getReturnType())) throw this.t.fail(node, "`flatMap` is only supported with a callback that returns an array");
        return `(Js.flat ${this.bindCallback("map", this.callback(args, 1, node, env), list, lines)})`;
      }
      case "findIndex": if (this.t.doubles) throw this.t.fail(node, "`findIndex` on doubles isn't bridged yet — write the loop, or keep the index an integer"); return this.bindCallback("findIndex", this.callback(args, 1, node, env), list, lines);
      case "slice":
        if (args.length === 0) return list;
        if (args.length === 1) return `(Js.sliceFrom ${list} ${this.numIndex(args[0], env, lines)})`;
        return `(Js.slice ${list} ${this.numIndex(args[0], env, lines)} ${this.numIndex(args[1], env, lines)})`;
      case "join": {
        if (!(item.flags & ts.TypeFlags.StringLike)) throw this.t.fail(node, "`join` is only supported on strings for now");
        return `(Js.join ${list} ${args[0] ? this.expression(args[0], env, lines) : this.text(",")})`;
      }
      case "concat":
        if (args.length !== 1 || !this.isArray(args[0])) throw this.t.fail(node, "only `concat` of one array is supported for now");
        return `(${list} ++ ${this.expression(args[0], env, lines)})`;
      case "map": case "filter": case "some": case "every": case "find": {
        const result = this.bindCallback(method === "some" ? "some_" : method, this.callback(args, 1, node, env), list, lines);
        if (method !== "filter" || !this.nullable(item)) return result;
        // A type guard removed the nullish values, so the result holds plain values.
        const kept = this.checker.getTypeArguments(this.checker.getApparentType(this.typeOf(node)))[0];
        return this.nullable(kept) ? result : this.bind(`Js.unwrapAll ${result}`, lines);
      }
      case "reduce": {
        if (args.length !== 2) throw this.t.fail(node, "`reduce` needs an initial value");
        const signature = this.checker.getResolvedSignature(node);
        const start = this.convert(args[1], signature.getReturnType(), env, lines);
        return this.bindCallback("reduce", this.callback(args, 2, node, env), `${start} ${list}`, lines);
      }
      default: throw this.t.fail(node, `\`.${method}\` is not supported on arrays yet`);
    }
  }

  isRegex(node) {
    const e = unwrap(node);
    return ts.isRegularExpressionLiteral(e) || this.typeOf(e).symbol?.name === "RegExp";
  }

  // A regular expression written as a literal, or a `const` set to one.
  regex(node) {
    let e = unwrap(node), named = false;
    if (ts.isIdentifier(e)) {
      const declaration = this.symbol(e)?.valueDeclaration;
      if (declaration && ts.isVariableDeclaration(declaration) && ts.getCombinedNodeFlags(declaration) & ts.NodeFlags.Const && declaration.initializer) {
        e = unwrap(declaration.initializer);
        named = true;
        if (ts.getCombinedModifierFlags(declaration) & ts.ModifierFlags.Export || !this.regexUsesOnly(declaration)) {
          throw this.t.fail(node, "a named regular expression is only supported when the module uses it only with `test`, `replace`, `replaceAll`, `split` or `match`");
        }
      }
    }
    if (!ts.isRegularExpressionLiteral(e)) throw this.t.fail(node, "a regular expression is only supported as a literal or a `const` set to one");
    const cut = e.text.lastIndexOf("/");
    try {
      return { ...parseRegex(e.text.slice(1, cut), e.text.slice(cut + 1)), named };
    } catch (error) {
      throw this.t.fail(node, error.message);
    }
  }

  // Any other use (`R.compile(...)`, `R.lastIndex = 1`, passing it on) could change what it matches.
  regexUsesOnly(declaration) {
    const symbol = this.symbol(declaration.name);
    let only = true;
    const visit = n => {
      if (ts.isIdentifier(n) && n !== declaration.name && this.symbol(n) === symbol) {
        const p = n.parent;
        only &&= (ts.isPropertyAccessExpression(p) && p.expression === n && p.name.text === "test" && ts.isCallExpression(p.parent) && p.parent.expression === p)
          || (ts.isCallExpression(p) && p.arguments[0] === n && ts.isPropertyAccessExpression(p.expression) && ["replace", "replaceAll", "split", "match"].includes(p.expression.name.text));
      }
      ts.forEachChild(n, visit);
    };
    visit(declaration.getSourceFile());
    return only;
  }

  regexCall(value, method, node, env, lines) {
    const args = node.arguments, re = this.regex(args[0]);
    if (method === "match") throw this.t.fail(node, "`match` with a regular expression is only supported compared with `null`");
    if (args.length !== (method === "split" ? 1 : 2) || (method !== "split" && !this.isString(args[1]))) {
      throw this.t.fail(node, `\`${method}\` with a regular expression is only supported with a string replacement and no limit`);
    }
    if (method === "split") {
      if (re.groups) throw this.t.fail(node, "`split` on a regular expression with capturing groups is not supported yet");
      return this.bind(`Js.reSplit ${re.lean} ${re.ic} ${value}`, lines);
    }
    if (method === "replaceAll" && !re.global) throw this.t.fail(node, "`replaceAll` needs a regular expression with the flag `g`");
    return this.bind(`Js.reReplace ${re.lean} ${re.ic} ${re.global} ${value} ${this.expression(args[1], env, lines)}`, lines);
  }

  // `s.match(re)` compared with `null` asks what `re.test(s)` does.
  regexMatch(node) {
    const e = unwrap(node);
    return ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && e.expression.name.text === "match" && !e.expression.questionDotToken
      && e.arguments.length === 1 && this.isRegex(e.arguments[0]) && this.isString(e.expression.expression) ? e : undefined;
  }

  matchTest(node, env, lines) {
    const op = node.operatorToken.kind;
    const different = op === ts.SyntaxKind.ExclamationEqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsToken;
    if (!different && op !== ts.SyntaxKind.EqualsEqualsEqualsToken && op !== ts.SyntaxKind.EqualsEqualsToken) return undefined;
    const [call, other] = this.regexMatch(node.left) ? [unwrap(node.left), unwrap(node.right)] : [unwrap(node.right), unwrap(node.left)];
    if (!this.regexMatch(call) || other.kind !== ts.SyntaxKind.NullKeyword) return undefined;
    const re = this.regex(call.arguments[0]);
    const found = this.bind(`Js.reTest ${re.lean} ${re.ic} ${this.expression(call.expression.expression, env, lines)}`, lines);
    return different ? `${found} = true` : `¬(${found} = true)`;
  }

  stringMethod(callee, node, env, lines) {
    return this.stringCall(this.expression(callee.expression, env, lines), callee.name.text, node, env, lines);
  }

  // `x?.trim().toLowerCase()` on an optional string. A missing `x` skips the whole
  // chain, arguments included, so everything after `?.` runs inside the `some` arm.
  optionalChain(node, env, lines) {
    const links = [];
    for (let at = node; ts.isCallExpression(at) && ts.isPropertyAccessExpression(unwrap(at.expression)); at = unwrap(unwrap(at.expression).expression)) {
      links.unshift(at);
      if (unwrap(at.expression).questionDotToken) break;
    }
    const first = links[0] && unwrap(links[0].expression);
    if (!first?.questionDotToken || links.at(-1) !== node) return undefined;
    // `x!?.m()`: the `!` is compile-time only — the `?.` still skips the call.
    const peeled = unwrap(first.expression);
    const base = ts.isNonNullExpression(peeled) ? unwrap(peeled.expression) : peeled;
    const type = this.typeOf(base);
    if (!this.nullable(type)) return undefined;
    // `xs?.includes(v)` on an optional array of strings or numbers.
    const bare = this.checker.getNonNullableType(type);
    if (this.checker.isArrayType(bare) && links.length === 1 && unwrap(node.expression).name.text === "includes" && node.arguments.length === 1) {
      const item = this.checker.getTypeArguments(bare)[0];
      if (this.t.mayBeObject(item)) throw this.t.fail(node, "`includes` on objects compares identity, which is not supported");
      const path = n => { n = unwrap(n); return ts.isIdentifier(n) || (ts.isPropertyAccessExpression(n) && path(n.expression)); };
      if (!path(base)) throw this.t.fail(node, "`?.` on an expression is not supported yet");
      const present = this.fresh(), arm = [];
      const subject = this.expression(base, env, lines);
      const value = `(Js.includes ${present} ${this.convert(node.arguments[0], item, env, arm)})`;
      const fresh = this.fresh();
      lines.push(`let ${fresh} ← match ${subject} with`, `  | some ${present} => do`,
        ...arm.map(line => `    ${line}`), `    Result.ok (some ${value})`, "  | none => Result.ok none");
      return fresh;
    }
    if (this.leanOf(bare, base) !== "Js.Str") return undefined;
    if (!ts.isIdentifier(base) && !this.isFieldPath(base)) throw this.t.fail(node, "`?.` on an expression is not supported yet");
    const present = this.fresh(), arm = [];
    let value = present;
    for (const link of links) value = this.stringCall(value, unwrap(link.expression).name.text, link, env, arm);
    // `v?.at(0)` yields `undefined` both on a missing `v` and past the end: a
    // nullable chain result means the last link is an Option already — wrap it
    // in `some` once and `Option.isNone` would stay false out of bounds.
    const wrapped = this.nullable(this.typeOf(node)) ? `Result.ok ${value}` : `Result.ok (some ${value})`;
    const fresh = this.fresh();
    lines.push(`let ${fresh} ← match ${this.expression(base, env, lines)} with`, `  | some ${present} => do`,
      ...arm.map(line => `    ${line}`), `    ${wrapped}`, "  | none => Result.ok none");
    return fresh;
  }

  stringCall(value, method, node, env, lines) {
    const args = node.arguments;
    const text = index => {
      if (!args[index] || !this.isString(args[index])) throw this.t.fail(node, `\`${method}\` is only supported with a string here, because it would otherwise take a regular expression`);
      return this.expression(args[index], env, lines);
    };
    const count = index => this.numIndex(args[index], env, lines);
    const none = () => { if (args.length) throw this.t.fail(node, `\`${method}\` with arguments is not supported yet`); };
    const exactly = n => { if (args.length !== n) throw this.t.fail(node, `\`${method}\` with these arguments is not supported yet`); };
    if (["split", "replace", "replaceAll", "match"].includes(method) && args[0] && this.isRegex(args[0])) return this.regexCall(value, method, node, env, lines);
    switch (method) {
      case "charAt": exactly(1); return `(Js.charAt ${value} ${count(0)})`;
      case "slice":
        if (args.length === 1) return `(Js.sliceFrom ${value} ${count(0)})`;
        exactly(2); return `(Js.slice ${value} ${count(0)} ${count(1)})`;
      case "substring": exactly(2); return `(Js.substring ${value} ${count(0)} ${count(1)})`;
      case "startsWith": exactly(1); return `(Js.startsWith ${value} ${text(0)})`;
      case "endsWith": exactly(1); return `(Js.endsWith ${value} ${text(0)})`;
      case "includes": exactly(1); return `(Js.strIncludes ${value} ${text(0)})`;
      case "indexOf": exactly(1); return this.bind(`Js.${this.t.doubles ? "Dbl." : ""}strIndexOf ${value} ${text(0)}`, lines);
      case "lastIndexOf": exactly(1); return this.bind(`Js.${this.t.doubles ? "Dbl." : ""}strLastIndexOf ${value} ${text(0)}`, lines);
      case "charCodeAt": exactly(1); return this.bind(`Js.${this.t.doubles ? "Dbl." : ""}charCodeAt ${value} ${count(0)}`, lines);
      case "trim": none(); return `(Js.trim ${value})`;
      case "trimStart": none(); return `(Js.trimStart ${value})`;
      case "trimEnd": none(); return `(Js.trimEnd ${value})`;
      case "toLowerCase": none(); return this.bind(`Js.toLower ${value}`, lines);
      case "toUpperCase": none(); return this.bind(`Js.toUpper ${value}`, lines);
      case "toString": none(); return value;
      case "split": exactly(1); return `(Js.split ${value} ${text(0)})`;
      case "replace": exactly(2); return this.bind(`Js.replace ${value} ${text(0)} ${text(1)}`, lines);
      case "replaceAll": exactly(2); return this.bind(`Js.replaceAll ${value} ${text(0)} ${text(1)}`, lines);
      case "concat": exactly(1); return `(${value} ++ ${text(0)})`;
      case "at": exactly(1); return `(Js.strAt ${value} ${count(0)})`;
      case "repeat": exactly(1); return this.bind(`Js.strRepeat ${value} ${count(0)}`, lines);
      case "padStart": case "padEnd":
        if (args.length !== 1) exactly(2);
        return this.bind(`Js.${method} ${value} ${count(0)} ${args.length === 2 ? text(1) : this.text(" ")}`, lines);
      default: throw this.t.fail(node, `\`.${method}\` is not supported on strings yet`);
    }
  }

  collectionMethod(callee, node, env, lines, receiver = undefined) {
    const method = callee.name.text;
    if (MUTATING.has(method)) throw this.t.fail(node, `\`${method}\` is only supported as its own statement, and its result can't be used yet`);
    const value = receiver ? receiver.value : this.expression(callee.expression, env, lines);
    const { kind, args: types } = this.t.collection(receiver ? receiver.type : this.typeOf(callee.expression));
    const key = () => this.convert(node.arguments[0], types[0], env, lines);
    if (kind === "Map" && method === "get") return `(Js.dictGet ${value} ${key()})`;
    if (kind === "Map" && method === "has") return `(Js.dictHas ${value} ${key()})`;
    if (kind === "Set" && method === "has") return `(Js.setHas ${value} ${key()})`;
    throw this.t.fail(node, `\`.${method}\` is not supported here yet`);
  }

  // Functions on numbers that JavaScript provides.
  builtin(callee, node, env, lines) {
    const args = node.arguments;
    const global = ts.isIdentifier(callee) && !this.isLocal(callee);
    const onNumber = ts.isPropertyAccessExpression(callee) && !callee.questionDotToken
      && ts.isIdentifier(callee.expression) && callee.expression.text === "Number" && !this.isLocal(callee.expression);
    const onArray = ts.isPropertyAccessExpression(callee) && !callee.questionDotToken
      && ts.isIdentifier(callee.expression) && callee.expression.text === "Array" && !this.isLocal(callee.expression);
    const named = global ? callee.text : onNumber ? `Number.${callee.name.text}` : onArray ? `Array.${callee.name.text}` : undefined;
    const test = name => {
      const f = this.t.doubles ? { isFinite: "isFinite", isNaN: "isNaN", isInteger: "isInteger", isSafeInteger: "isSafe" }[name] : name;
      const expr = this.expression(args[0], env, lines);
      if (this.t.doubles && this.nullable(this.typeOf(args[0])))
        return this.isOptionalNumber(args[0]) ? `(((${expr}).map Js.Dbl.${f}).getD false)` : undefined;
      if (!this.isNumber(args[0])) return undefined;
      return `(Js.${this.t.doubles ? "Dbl." : ""}${f} ${expr})`;
    };
    if (args.length === 1) {
      switch (named) {
        case "Number.isFinite": case "Number.isInteger": case "Number.isSafeInteger":
          if (this.t.doubles && this.nullable(this.typeOf(args[0])) && !this.isOptionalNumber(args[0])) break;
          if (!this.t.doubles && this.nullable(this.typeOf(args[0])) && this.isOptionalNumber(args[0])) return `(Option.isSome ${this.expression(args[0], env, lines)})`;
          return test({ isFinite: "isFinite", isInteger: "isInteger", isSafeInteger: "isSafeInteger" }[callee.name.text]);
        case "isFinite": return test("isFinite");
        case "isNaN": case "Number.isNaN": return test("isNaN");
        case "Boolean": return `(decide (¬¬(${this.condition(args[0], env, lines)})))`;
        case "BigInt":
          // A safe-integer `number` is exactly the integer `BigInt` converts it to.
          // In doubles mode a non-integer argument throws instead, so there is no
          // exact total conversion there.
          if (this.nullable(this.typeOf(args[0]))) break;
          if (this.isBigInt(args[0])) return this.expression(args[0], env, lines);
          if (!this.t.doubles && this.isNumber(args[0])) {
            return `(${this.valueOf(args[0], env, lines)})`;
          }
          break;
        case "Number":
          if (this.nullable(this.typeOf(args[0]))) break;
          if (this.isNumber(args[0])) return this.expression(args[0], env, lines);
          if (this.t.doubles) throw this.t.fail(node, "`Number(...)` only parses to an integer for now — compute with the string itself");
          if (this.isString(args[0])) return this.bind(`Js.numOfStr ${this.expression(args[0], env, lines)}`, lines);
          if (this.isBoolean(args[0])) return `(Js.boolNum ${this.expression(args[0], env, lines)})`;
          break;
        case "Array.isArray": {
          const type = this.typeOf(args[0]);
          if (!this.checker.isArrayType(this.checker.getNonNullableType(type))) throw this.t.fail(node, "`Array.isArray` is only supported on values typed as arrays");
          if (this.nullable(type)) return `(Option.isSome ${this.expression(args[0], env, lines)})`;
          return `(Js.isArray ${this.expression(args[0], env, lines)})`;
        }
        default:
      }
    }
    if (this.t.doubles && (named === "parseInt" || named === "Number.parseInt") && this.isString(args[0])) {
      throw this.t.fail(node, "`parseInt` only parses to an integer for now — compute with the string itself");
    }
    if ((named === "parseInt" || named === "Number.parseInt") && this.isString(args[0])) {
      if (args.length === 1) return this.bind(`Js.parseIntStr true ${this.expression(args[0], env, lines)}`, lines);
      const radix = args.length === 2 && unwrap(args[1]);
      if (radix && ts.isNumericLiteral(radix) && radix.text === "10") return this.bind(`Js.parseIntStr false ${this.expression(args[0], env, lines)}`, lines);
    }
    if (ts.isPropertyAccessExpression(callee) && !callee.questionDotToken) {
      const receiver = callee.expression, method = callee.name.text;
      if (method === "toFixed" && this.isNumber(receiver) && !this.nullable(this.typeOf(receiver))) {
        if (this.t.doubles) throw this.t.fail(node, "`toFixed` on a double isn't modelled — rounding to cents is exact only through `Math.round(x * 100) / 100`, and printing needs the host");
        const value = this.expression(receiver, env, lines);
        if (!args.length) return `(Js.numStr ${value})`;
        if (args.length === 1) return this.bind(`Js.toFixed ${value} ${this.numIndex(args[0], env, lines)}`, lines);
      }
      if (method === "toString" && !args.length && !this.nullable(this.typeOf(receiver))) {
        if (this.t.doubles && this.isNumber(receiver)) throw this.t.fail(node, "`toString` on a double isn't modelled — format it in the host, or keep its exact value");
        if (this.isNumber(receiver)) return `(Js.numStr ${this.expression(receiver, env, lines)})`;
        if (this.isBigInt(receiver)) return `(Js.intStr ${this.expression(receiver, env, lines)})`;
        if (this.isBoolean(receiver)) return `(Js.boolStr ${this.expression(receiver, env, lines)})`;
      }
    }
    return undefined;
  }

  isOptionalNumber(node) {
    const type = this.typeOf(node);
    return this.nothing(type) !== undefined && ["Js.Num", "Js.Dbl"].includes(this.leanOf(this.checker.getNonNullableType(type), node));
  }

  // `kebabCase` imported from "lodash" is `lodash::kebabCase`. Relative imports are this code.
  outsideName(callee) {
    if (!ts.isIdentifier(callee)) return undefined;
    const site = this.checker.getSymbolAtLocation(callee)?.declarations?.[0];
    if (!site || !ts.isImportSpecifier(site)) return undefined;
    const module = site.parent.parent.parent.moduleSpecifier.text;
    return module.startsWith(".") ? undefined : `${module}::${(site.propertyName ?? site.name).text}`;
  }

  assumedCall(key, instance, node, env, lines) {
    const signature = instance.target ?? instance;
    const site = signature.declaration;
    if (signature.target || (site?.typeParameters?.length ?? 0) !== (signature.typeParameters?.length ?? 0)) throw this.t.fail(node, `\`${key}\` is generic in a way that can't be assumed yet`);
    if (signature.typeParameters?.some(t => this.checker.getBaseConstraintOfType(t))) throw this.t.fail(node, `\`${key}\` has a type parameter with a bound, so it can't be assumed yet`);
    const listed = this.t.assumes.get(key);
    const found = this.checker.signatureToString(signature);
    const plain = text => text.replace(/\s+/g, " ").trim();
    // Listing the signature keeps it under the protected policy: the type a proof
    // relies on can't change through the code or through a package upgrade.
    if (plain(found) !== plain(listed)) throw this.t.fail(node, `\`${key}\` has the signature \`${found}\`, but \`assumes\` lists \`${listed}\``);
    if (site?.parameters.some(p => p.dotDotDotToken)) throw this.t.fail(node, `\`${key}\` takes a rest parameter, so it can't be assumed yet`);
    const parameters = signature.getParameters();
    // Assuming a call means the same arguments give the same result, which a
    // function of nothing could only satisfy by being a constant.
    if (!parameters.length) throw this.t.fail(node, `\`${key}\` takes no arguments, so it can't be a function of its inputs`);
    if (node.arguments.length > parameters.length) throw this.t.fail(node, "too many arguments");
    const lean = this.t.declareAssumed(key, signature, node);
    const given = instance.getParameters();
    const pairs = parameters.map((parameter, index) => [parameter, given[index]].map(p => this.t.type(this.checker.getTypeOfSymbolAtLocation(p, node), node)));
    pairs.push([signature.getReturnType(), instance.getReturnType()].map(t => this.t.type(t, node)));
    const typeArgs = this.typeArgs((signature.typeParameters ?? []).map(t => name(t.symbol.name)), pairs, key, node);
    const args = given.map((parameter, index) => {
      const argument = node.arguments[index];
      if (argument) return this.convert(argument, this.checker.getTypeOfSymbolAtLocation(parameter, node), env, lines);
      if (!site.parameters[index].questionToken) throw this.t.fail(node, "a missing argument");
      return "none";
    });
    this.t.noteAssumed([key]);
    return this.bind(`_root_.${lean} ${[...typeArgs, ...args].join(" ")}`, lines);
  }

  isPromise(node) {
    const symbol = this.typeOf(node).symbol;
    const declaration = symbol?.declarations?.[0];
    return symbol?.name === "Promise" && Boolean(declaration) && this.t.program.isSourceFileDefaultLibrary(declaration.getSourceFile());
  }

  awaiting(node, env, lines) {
    if (this.effMode) throw this.t.fail(node, "use `yield*` in `Effect` code, not `await`");
    if (!this.async) throw this.t.fail(node, "`await` outside an `async` function");
    const inner = unwrap(node.expression);
    if (!ts.isCallExpression(inner)) throw this.t.fail(node, "`await` is only supported on a call for now");
    return this.call(inner, env, lines, true);
  }

  // -------------------------------------------------------------- Effect (phase 1)

  // An expression whose value is an `Effect`, as an `Eff` term. Calls route through `call`
  // with `wantApp` so the `Eff` stays an application rather than being bound.
  eff(node, env, lines) {
    node = unwrap(node);
    if (ts.isCallExpression(node)) {
      const callee = unwrap(node.expression);
      const member = this.t.effectMember(callee);
      if (member === "pipe" && node.arguments.length >= 1) return this.pipeFold(node.arguments[0], [...node.arguments].slice(1), env, lines);
      if (member) return this.effectApply(member, node, env, lines);
      if (ts.isPropertyAccessExpression(callee) && callee.name.text === "pipe" && this.t.effectOf(this.typeOf(callee.expression), callee.expression)) {
        return this.pipeFold(callee.expression, [...node.arguments], env, lines);
      }
      return this.call(node, env, lines, false, true);
    }
    if (ts.isAsExpression(node) || ts.isNonNullExpression(node)) return this.eff(node.expression, env, lines);
    if (ts.isIdentifier(node)) {
      // A `let e := <eff>` variable is itself the `Eff` term for the `Effect` it holds.
      const symbol = this.symbol(node);
      if (symbol && env.get(symbol)?.isEffect) return this.current(symbol, env);
    }
    if (ts.isConditionalExpression(node)) {
      const arm = (onPath, next) => {
        const inner = [];
        const term = this.eff(onPath ? node.whenTrue : node.whenFalse, next, inner);
        return inner.length ? ["do", ...this.indent([...inner, `(${term})`])] : [`(${term})`];
      };
      const narrowed = this.testNarrowing(node.condition, env);
      if (narrowed) {
        const arms = narrowed((onPath, next) => arm(onPath, next));
        return `(${arms.join("\n")})`;
      }
      const test = this.condition(node.condition, env, lines);
      return `(if ${test} then ${arm(true, env).join("\n")} else ${arm(false, env).join("\n")})`;
    }
    throw this.t.fail(node, "this expression doesn't make a supported `Effect`");
  }

  // `pipe(e, c1, c2, …)` / `e.pipe(c1, c2, …)`: each stage is an `Eff → Eff` term folded over.
  pipeFold(first, combos, env, lines) {
    if (!this.t.effectOf(this.typeOf(first), first)) throw this.t.fail(first, "`pipe` here applies to an `Effect`");
    let acc = this.eff(first, env, lines);
    for (const combo of combos) acc = `((${this.effCombinator(combo, env, lines)}) ${acc})`;
    return acc;
  }

  // The `Effect.X` member used inside `eff`, as an `Eff` term. Anything `run*` leaves the model.
  effectApply(member, node, env, lines) {
    const args = [...node.arguments];
    const refused = EFFECT_REFUSED[member];
    if (refused) throw this.t.fail(node, refuseEffect(member, refused));
    if (EFFECT_COMBINATORS.has(member)) {
      // The data-first form `Effect.map(e, f)`: peel the `Effect` off and apply the stage.
      const head = args[0] && unwrap(args[0]);
      if (head && this.t.effectOf(this.typeOf(head), head)) {
        return `(${this.combText(member, args.slice(1), node, env, lines)} ${this.eff(head, env, lines)})`;
      }
      throw this.t.fail(node, `\`Effect.${member}\` is a combinator — apply it in a \`pipe\` chain or as \`Effect.${member}(effect, …)\``);
    }
    const cb = (i, count = 1) => this.syncCallback(args[i], count, node, env).join("\n");
    switch (member) {
      case "succeed": {
        if (args.length !== 1) throw this.t.fail(node, "`Effect.succeed` takes one argument");
        // Keep the argument's synchronous arithmetic in the `Result` monad. In a `do` of
        // `Eff` it would otherwise become a chain of trivially lifted binds, which both the
        // kernel and the bridge tactic read one nested bind at a time.
        const pureLines = [];
        const value = this.convert(args[0], this.effResultType ?? this.typeOf(args[0]), env, pureLines);
        if (!pureLines.length) return `(Js.Eff.pure ${value})`;
        return `(liftM (do\n${pureLines.map(l => `    ${l}`).join("\n")}\n    Result.ok (${value})))`;
      }
      case "fail": {
        if (args.length !== 1) throw this.t.fail(node, "`Effect.fail` takes one argument");
        return `(Js.Eff.fail ${this.t.failureTerm(args[0], this, env, lines)})`;
      }
      case "sync": {
        if (args.length !== 1) throw this.t.fail(node, "`Effect.sync` takes a `() =>` thunk");
        const body = this.resultBlock(args[0], env);
        return `(liftM (do\n${body.map(l => `    ${l}`).join("\n")}))`;
      }
      case "die": case "dieMessage": case "dieSync":
        return "Js.Eff.die";
      case "orDie": {
        if (args.length !== 1) throw this.t.fail(node, "`Effect.orDie` takes one `Effect`");
        return `(Js.Eff.orDie ${this.eff(args[0], env, lines)})`;
      }
      case "zip": {
        if (args.length !== 2) throw this.t.fail(node, "`Effect.zip` takes two `Effect`s");
        return `(Js.Eff.zipWith ${this.eff(args[0], env, lines)} ${this.eff(args[1], env, lines)} (fun a b => Result.ok (a, b)))`;
      }
      case "failSync": {
        if (args.length !== 1) throw this.t.fail(node, "`Effect.failSync` takes a `() => TaggedError` thunk");
        const fn = unwrap(args[0]);
        if (!fn || !(ts.isArrowFunction(fn) || ts.isFunctionExpression(fn)) || fn.parameters.length) {
          throw this.t.fail(node, "`Effect.failSync` takes a `() => TaggedError` thunk");
        }
        const returns = this.checker.getReturnTypeOfSignature(this.checker.getSignatureFromDeclaration(fn));
        const out = this.t.failureEntries(returns, fn);
        if (out.length !== 1) throw this.t.fail(fn, "`Effect.failSync` must produce one `TaggedError`, not a union");
        const sub = this.effScope(fn);
        const flow = { ...sub.functionFlow(returns, "_"), ret: v => [`Js.Eff.fail (Proofci.Effects.Failure.${out[0].ctor} ${v})`] };
        const inner = new Map(env);
        const body = ts.isBlock(fn.body) ? sub.block([...fn.body.statements], flow, inner) : sub.returning(fn.body, flow, inner);
        return `(do\n${body.map(l => `    ${l}`).join("\n")})`;
      }
      case "filterOrDie": {
        if (args.length < 2) throw this.t.fail(node, "`Effect.filterOrDie` takes an `Effect` and a predicate");
        return `(do let a ← ${this.eff(args[0], env, lines)}; let c ← ((${cb(1)}) a); if c then Result.ok a else Js.Eff.die)`;
      }
      case "service": {
        if (args.length !== 1) throw this.t.fail(node, "`Effect.service` takes one service tag");
        const tagged = this.t.serviceTagEntry(args[0]);
        if (!tagged) throw this.t.fail(node, "`Effect.service` takes a `Context.Service`/`Context.Tag` tag");
        if (tagged.undeclared) {
          throw this.t.fail(node, `\`Effect.service(${tagged.undeclared.name})\` asks for a service \`effects\` doesn't list — add a \`service: ${tagged.key}\` entry`);
        }
        this.t.noteEffects([tagged.entry.id]);
        return `(Js.Eff.pure ⟨${serviceHandle(tagged.entry.id)}⟩ : Proofci.Effects.Eff Js.Handle)`;
      }
      case "try": return this.effectTry(args, node, env, lines);
      case "fromNullishOr": case "fromOption": return this.effectFromAbsent(member, args, node, env, lines);
      case "promise": {
        if (args.length !== 1) throw this.t.fail(node, "`Effect.promise` takes one zero-argument thunk");
        const operation = this.promiseOperation(args[0], node, env, lines, "promise");
        return `(Js.Eff.tryCatch ${operation} (fun _ => Js.Eff.die))`;
      }
      case "tryPromise": return this.effectTryPromise(args, node, env, lines);
      case "gen": {
        const gen = args.length === 1 && unwrap(args[0]);
        if (!gen || !ts.isFunctionExpression(gen) || !gen.asteriskToken) {
          throw this.t.fail(node, "`Effect.gen` takes a `function*` — `yield*` each effect it runs");
        }
        return `(do\n${this.indent(this.effStatements(gen, new Map(env))).join("\n")})`;
      }
      case "suspend": {
        const fn = args.length === 1 && unwrap(args[0]);
        if (!fn || !(ts.isArrowFunction(fn) || ts.isFunctionExpression(fn)) || fn.parameters.length) {
          throw this.t.fail(node, "`Effect.suspend` takes a `() => Effect` thunk");
        }
        return this.effThunk(fn, env, node);
      }
      case "all": return this.effectAll(args, node, env, lines);
      case "forEach": {
        if (args.length < 2) throw this.t.fail(node, "`Effect.forEach` takes an array and a function");
        const options = args[2] && unwrap(args[2]);
        if (options && ts.isObjectLiteralExpression(options)) {
          const concurrency = options.properties.find(p => ts.isPropertyAssignment(p) && ts.isIdentifier(p.name) && p.name.text === "concurrency");
          if (concurrency) {
            const value = unwrap(concurrency.initializer);
            const sequential = (ts.isNumericLiteral(value) && value.text === "1") || (ts.isStringLiteral(value) && value.text === "sequential");
            if (!sequential) throw this.t.fail(node, "only sequential `Effect.forEach` is supported — concurrent effects race on the model");
          }
        }
        return `(Js.Eff.forEach ${this.convert(args[0], this.typeOf(args[0]), env, lines)} (${this.effCallbackText(args[1], 1, env, node).join("\n")}))`;
      }
      case "log": case "logDebug": case "logInfo": case "logWarning": case "logError": case "logFatal":
      case "logTrace": case "logWithLevel": case "annotateCurrentSpan": case "annotateLogs":
      case "annotateSpans": case "withLogSpan": {
        // Logging is a no-op in the model, but the arguments still evaluate.
        const evaluated = args.map(a => `    let _ := ${this.convert(a, this.typeOf(a), env, lines)}`);
        return `(liftM (do\n${evaluated.join("\n")}\n    Result.ok ()))`;
      }
      case "fn": case "fnUntraced": case "fnUntracedEager":
        throw this.t.fail(node, `\`Effect.${member}\` declares a function — use it as \`const f = Effect.${member}("f")(function* () {…})\` at module level`);
      default:
        throw this.t.fail(node, `\`Effect.${member}\` is not supported yet`);
    }
  }

  // A value-level `Option.<member>(…)` call of the `effect` package. The model's `Option A`
  // is the Lean `Option A`, so these are its constructors and tests.
  optionCall(member, node, env, lines) {
    const args = [...node.arguments];
    const optionType = effectOptionOf(ts, this.checker, this.typeOf(node));
    const argType = args[0] && this.typeOf(args[0]);
    const nullishArg = argType && ((argType.isUnion() && this.t.nullish(argType)) || argType.flags & (ts.TypeFlags.Null | ts.TypeFlags.Undefined));
    switch (member) {
      case "some": {
        if (args.length !== 1 || !optionType) throw this.t.fail(node, "`Option.some` takes one value");
        return `(some ${this.convert(args[0], optionType, env, lines)})`;
      }
      case "none": {
        const contextual = this.checker.getContextualType(node);
        const inner = [optionType, contextual && effectOptionOf(ts, this.checker, contextual)].find(t => t && !(t.flags & ts.TypeFlags.Never));
        if (args.length || !inner) throw this.t.fail(node, "`Option.none()` needs its value type — write `Option.none<T>()` or give the binding an `Option<T>` type");
        return `(none : Option ${this.t.type(inner, node)})`;
      }
      case "fromNullishOr": case "fromUndefinedOr": {
        if (args.length !== 1 || !optionType) throw this.t.fail(node, `\`Option.${member}\` takes one value`);
        if (member === "fromUndefinedOr" && argType.isUnion() && argType.types.some(t => t.flags & ts.TypeFlags.Null)) {
          throw this.t.fail(node, "`Option.fromUndefinedOr` of a value that can be `null` is not supported — the model's `Option` has one empty case; use `Option.fromNullishOr`");
        }
        const value = this.convert(args[0], argType, env, lines);
        if (argType.flags & (ts.TypeFlags.Null | ts.TypeFlags.Undefined)) return `(none : Option ${this.t.type(optionType, node)})`;
        return nullishArg ? value : `(some ${value})`;
      }
      case "isSome": case "isNone": {
        if (args.length !== 1 || !effectOptionOf(ts, this.checker, argType)) throw this.t.fail(node, `\`Option.${member}\` takes one \`Option\``);
        return `(Option.${member} ${this.convert(args[0], argType, env, lines)})`;
      }
      case "getOrUndefined": {
        if (args.length !== 1 || !effectOptionOf(ts, this.checker, argType)) throw this.t.fail(node, "`Option.getOrUndefined` takes one `Option`");
        return this.convert(args[0], argType, env, lines);
      }
    }
    throw this.t.fail(node, `\`Option.${member}\` is not supported yet`);
  }

  // `Schema.decodeUnknownEffect(S)(input)` and its `decodeEffect`/`encodeEffect`/
  // `encodeUnknownEffect` siblings, for a schema a `decode:`/`encode:` effects entry
  // names: one oracle step, recorded in the history with its input, whose answer is
  // a value of the schema's type or a typed `SchemaError`. The schema itself is not
  // modelled — see docs/research/effect.md §5 for what that does and doesn't promise.
  schemaCall(member, inner, node, env, lines) {
    if (!this.effMode) throw this.t.fail(node, `\`Schema.${member}\` is only supported inside a function that returns an \`Effect\``);
    const direction = SCHEMA_OPS[member];
    const schema = inner.arguments[0] && unwrap(inner.arguments[0]);
    if (!schema || !ts.isIdentifier(schema)) {
      throw this.t.fail(node, `\`Schema.${member}\` takes a schema constant by name — declare it as a module-level \`const\` and list it under \`effects\` as \`${direction}: file.ts::Name\``);
    }
    let symbol = this.checker.getSymbolAtLocation(schema);
    if (symbol && symbol.flags & ts.SymbolFlags.Alias) symbol = this.checker.getAliasedSymbol(symbol);
    const declaration = symbol?.valueDeclaration;
    const list = declaration?.parent;
    if (!declaration || !ts.isVariableDeclaration(declaration) || !ts.isIdentifier(declaration.name) || declaration.getSourceFile().isDeclarationFile
        || !(list && ts.isVariableDeclarationList(list) && list.flags & ts.NodeFlags.Const) || !ts.isSourceFile(list.parent?.parent)) {
      throw this.t.fail(node, `\`Schema.${member}\`'s schema must be a module-level \`const\` of the package, so an \`effects\` entry can name it`);
    }
    const file = relative(this.t.root, realpathSync(declaration.getSourceFile().fileName)).split(sep).join("/");
    const key = `${file}::${declaration.name.text}`;
    const entry = this.t.schemaEffects[direction].get(key);
    if (!entry) {
      throw this.t.fail(node, `\`Schema.${member}(${declaration.name.text})\` is an outside operation \`effects\` doesn't list — add a \`${direction}: ${key}\` entry`);
    }
    if (node.arguments.length < 1) throw this.t.fail(node, `\`Schema.${member}(${declaration.name.text})\` must be applied to the value it ${direction}s`);
    const effT = this.t.effectOf(this.typeOf(node), node);
    if (!effT) throw this.t.fail(node, `\`Schema.${member}\` must make an \`Effect\` here`);
    const inputType = this.typeOf(node.arguments[0]);
    const op = this.t.declareSchemaEffect(entry, direction, member, key, inputType, effT, node);
    const arg = this.convert(node.arguments[0], inputType, env, lines);
    this.t.noteEffects([entry.id]);
    return `(Proofci.Effects.callSettled .${op.lean} ${arg} >>= Js.Eff.settle)`;
  }

  // `Effect.fromNullishOr(x)` / `Effect.fromOption(o)`: the value, or a typed
  // `NoSuchElementError` failure when it is absent. Effect 4 no longer makes an `Option`
  // yieldable (`yield* option` is a type error and a defect at run time), so these two
  // are the boundary between an absent value and the failure channel. The model reads
  // `null`, `undefined` and `Option.none()` as the same `none`; `fromNullishOr` fails on
  // all three and only on them (`0`, `""` and `false` succeed), as the pinned runtime does.
  effectFromAbsent(member, args, node, env, lines) {
    if (args.length !== 1) {
      throw this.t.fail(node, member === "fromOption"
        ? "`Effect.fromOption` with an `onNone` thunk is not supported yet — use `Effect.fromOption(option)` and `Effect.mapError`/`catchTag(\"NoSuchElementError\", …)`"
        : "`Effect.fromNullishOr` takes one value");
    }
    const argType = this.typeOf(args[0]);
    if (member === "fromOption" && !effectOptionOf(ts, this.checker, argType)) {
      throw this.t.fail(node, "`Effect.fromOption` here takes an `Option` value — the lazy `fromOption(() => error)` form is not supported yet");
    }
    const effT = this.t.effectOf(this.typeOf(node), node);
    const [failure] = this.t.failureEntries(effT?.e, node);
    if (!failure) throw this.t.fail(node, `\`Effect.${member}\`'s failure type is not \`NoSuchElementError\``);
    const fail = `Js.Eff.fail (Proofci.Effects.Failure.${failure.ctor} ⟨${leanString(failure.tag)}⟩)`;
    const value = this.convert(args[0], argType, env, lines);
    const absent = member === "fromOption" || (argType.isUnion() && this.t.nullish(argType)) || argType.flags & (ts.TypeFlags.Null | ts.TypeFlags.Undefined);
    if (!absent) return `(Js.Eff.pure ${value})`;
    if (argType.flags & (ts.TypeFlags.Null | ts.TypeFlags.Undefined)) return `(${fail})`;
    const v = this.fresh();
    return `(match ${value} with | some ${v} => Js.Eff.pure ${v} | none => ${fail})`;
  }

  // A `pipe` stage: `Effect.X(…)` standing for the `Eff → Eff` it becomes. `Effect.orDie`
  // is itself the combinator (no extra arguments), so it passes unapplied.
  effCombinator(node, env, lines) {
    const call_ = unwrap(node);
    const failStage = () => this.t.fail(node, "`pipe` stages must be `Effect` combinators like `Effect.map(f)` or `Effect.catchTag(\"E\", h)`");
    let member;
    let args;
    if (ts.isCallExpression(call_)) {
      member = this.t.effectMember(unwrap(call_.expression));
      args = [...call_.arguments];
    } else {
      member = this.t.effectMember(call_);
      if (member !== "orDie") throw failStage();
      args = [];
    }
    if (!member) throw failStage();
    const refused = EFFECT_REFUSED[member];
    if (refused) throw this.t.fail(node, refuseEffect(member, refused));
    return this.combText(member, args, node, env, lines);
  }

  // The `Eff → Eff` for an `Effect` combinator, given the arguments after any
  // data-first `Effect` (`Effect.map(e, f)` peels `e` off before this runs).
  combText(member, args, node, env, lines) {
    const cb = (i, count = 1) => this.syncCallback(args[i], count, node, env).join("\n");
    const isFn = n => n && (ts.isArrowFunction(unwrap(n)) || ts.isFunctionExpression(unwrap(n)));
    switch (member) {
      case "map": return `(fun m => Js.Eff.map m (${cb(0)}))`;
      case "flatMap": return `(fun m => m >>= (${this.effCallbackText(args[0], 1, env, node).join("\n")}))`;
      case "andThen": {
        const arg = args[0] && unwrap(args[0]);
        if (!arg) throw this.t.fail(node, "`Effect.andThen` takes an argument");
        if (isFn(arg)) {
          const returned = this.checker.getReturnTypeOfSignature(this.checker.getSignatureFromDeclaration(unwrap(arg)));
          if (this.t.effectOf(returned, arg)) return `(fun m => m >>= (${this.effCallbackText(arg, 1, env, node).join("\n")}))`;
          return `(fun m => Js.Eff.map m (${cb(0)}))`;
        }
        if (this.t.effectOf(this.typeOf(arg), arg)) return `(fun m => Js.Eff.zipRight m ${this.eff(arg, env, lines)})`;
        return `(fun m => Js.Eff.map m (fun _ => Result.ok ${this.convert(arg, this.typeOf(arg), env, lines)}))`;
      }
      case "tap": {
        const arg = args[0] && unwrap(args[0]);
        if (isFn(arg)) {
          const returned = this.checker.getReturnTypeOfSignature(this.checker.getSignatureFromDeclaration(unwrap(arg)));
          if (this.t.effectOf(returned, arg)) return `(fun m => Js.Eff.tap m (${this.effCallbackText(arg, 1, env, node).join("\n")}))`;
          return `(fun m => m >>= fun a => do let _ ← ((${cb(0)}) a); Result.ok a)`;
        }
        if (this.t.effectOf(this.typeOf(arg), arg)) return `(fun m => Js.Eff.tap m (fun _ => ${this.eff(arg, env, lines)}))`;
        throw this.t.fail(node, "`Effect.tap` takes a function or an `Effect`");
      }
      case "as": return `(fun m => Js.Eff.map m (fun _ => Result.ok ${this.convert(args[0], this.typeOf(args[0]), env, lines)}))`;
      case "asVoid": return "(fun m => Js.Eff.map m (fun _ => Result.ok ()))";
      case "asSome": return "(fun m => Js.Eff.map m (fun a => Result.ok (some a)))";
      case "zip": return `(fun m => Js.Eff.zipWith m ${this.eff(args[0], env, lines)} (fun a b => Result.ok (a, b)))`;
      case "zipRight": return `(fun m => Js.Eff.zipRight m ${this.eff(args[0], env, lines)})`;
      case "zipLeft": return `(fun m => Js.Eff.zipLeft m ${this.eff(args[0], env, lines)})`;
      case "zipWith": return `(fun m => Js.Eff.zipWith m ${this.eff(args[0], env, lines)} (${cb(1, 2)}))`;
      case "catch": case "catchAll": return `(fun m => Js.Eff.catchFail m ${this.failureCallback(args[0], env, node)})`;
      case "catchTag": {
        const tag = args[0] && unwrap(args[0]);
        if (args.length !== 2 || !ts.isStringLiteral(tag)) throw this.t.fail(node, "`Effect.catchTag` takes a tag string and a handler");
        const arm = this.tagHandlers([{ tag: tag.text, fn: args[1] }], env, node);
        return `(fun m => Js.Eff.catchTag m ${arm})`;
      }
      case "catchTags": {
        const obj = args[0] && unwrap(args[0]);
        if (!ts.isObjectLiteralExpression(obj)) throw this.t.fail(node, "`Effect.catchTags` takes `{ Tag: handler }`");
        const pairs = obj.properties.map(p => {
          if (!ts.isPropertyAssignment(p)) throw this.t.fail(p, "`Effect.catchTags` takes `{ Tag: handler }`");
          const tag = ts.isStringLiteral(p.name) || ts.isIdentifier(p.name) ? p.name.text : undefined;
          if (!tag) throw this.t.fail(p, "`Effect.catchTags` keys must be tag names");
          return { tag, fn: p.initializer };
        });
        const arm = this.tagHandlers(pairs, env, node);
        return `(fun m => Js.Eff.catchTag m ${arm})`;
      }
      case "orElse": {
        const arg = args[0] && unwrap(args[0]);
        if (!isFn(arg)) throw this.t.fail(node, "`Effect.orElse` takes a `() => Effect` thunk");
        return `(fun m => Js.Eff.catchFail m (fun _ => ${this.effThunk(arg, env, node)}))`;
      }
      case "orElseSucceed": {
        // `(error) => value` — every typed failure in the channel becomes a success.
        const arg = args[0] && unwrap(args[0]);
        if (!isFn(arg) || arg.parameters.length !== 1 || !ts.isIdentifier(arg.parameters[0].name)) {
          throw this.t.fail(node, "`Effect.orElseSucceed` takes an `(error) => …` function");
        }
        const pSym = this.symbol(arg.parameters[0].name);
        const pType = this.checker.getTypeOfSymbolAtLocation(pSym, arg.parameters[0]);
        const entries = this.t.failureEntries(pType, arg);
        const returns = this.checker.getReturnTypeOfSignature(this.checker.getSignatureFromDeclaration(arg));
        const sub = new Scope(this.t, arg);
        const flow = { ...sub.functionFlow(returns, "_"), ret: v => [`Js.Eff.pure ${v}`] };
        const arms = entries.map(entry => {
          const v = this.fresh();
          const inner = new Map(env);
          inner.set(pSym, { lean: v });
          const body = ts.isBlock(arg.body) ? sub.block([...arg.body.statements], flow, inner) : sub.returning(arg.body, flow, inner);
          return `  | .${entry.ctor} ${v} => do\n${body.map(l => `    ${l}`).join("\n")}`;
        });
        return `(fun m => Js.Eff.catchFail m (fun (e : Proofci.Effects.Failure) => match e with\n${arms.join("\n")}\n  | rest => Js.Eff.fail rest))`;
      }
      case "orElseFail": return `(fun m => Js.Eff.catchFail m ${this.failProducer(args[0], env, node)})`;
      case "mapError": return `(fun m => Js.Eff.mapError m ${this.errorMapper(args[0], env, node)})`;
      case "orDie": return "(fun m => Js.Eff.orDie m)";
      case "filterOrDie": return `(fun m => do let a ← m; let c ← ((${cb(0)}) a); if c then Result.ok a else Js.Eff.die)`;
      case "withSpan": case "annotateLogs": case "annotateSpans": case "withLogSpan":
        return "(fun m => m)";
      default: throw this.t.fail(node, `\`Effect.${member}\` is not a combinator — it produces an \`Effect\`, so it can't be a \`pipe\` stage`);
    }
  }

  // A fresh scope for `Effect` code: world-using, `yield*` allowed when `fn` is a `function*`.
  effScope(fn, gen) {
    const sub = new Scope(this.t, fn);
    sub.async = true;
    sub.effMode = true;
    sub.gen = gen ?? Boolean(fn.asteriskToken);
    // The `Eff` the body's tail produces — for `function*`s the inferred return type,
    // for `() => Effect` thunks the `Effect`'s `A`.
    const sig = this.checker.getSignatureFromDeclaration(fn);
    const ret = sig && this.checker.getReturnTypeOfSignature(sig);
    const effT = ret && this.t.effectOf(ret, fn);
    sub.effResult = ret ? this.t.type(effT ? effT.a : ret, fn) : "Unit";
    sub.effResultType = effT ? effT.a : ret;
    return sub;
  }

  // The statements of a body returning an `Effect` (a `function*` body, or an arrow's), in `sub`.
  effectBodyLines(sub, fn, env) {
    const returns = this.checker.getReturnTypeOfSignature(this.checker.getSignatureFromDeclaration(fn));
    const effT = this.t.effectOf(returns, fn);
    const flow = sub.functionFlow(effT ? effT.a : returns, this.t.type(effT ? effT.a : returns, fn));
    return ts.isBlock(fn.body) ? sub.block([...fn.body.statements], flow, env) : sub.returning(fn.body, flow, env);
  }

  // The statements of a `function*` body, in a fresh scope that allows `yield*`.
  effStatements(fn, env) {
    return this.effectBodyLines(this.effScope(fn), fn, env);
  }

  // A `Result`-returning thunk's body, in a plain (sync) scope: a `throw` is a defect.
  resultBlock(fnNode, env) {
    const fn = unwrap(fnNode);
    if (!fn || !(ts.isArrowFunction(fn) || ts.isFunctionExpression(fn)) || fn.parameters.length) {
      throw this.t.fail(fnNode, "a `() =>` thunk is expected here");
    }
    const sub = new Scope(this.t, fn);
    const returns = this.checker.getReturnTypeOfSignature(this.checker.getSignatureFromDeclaration(fn));
    const flow = sub.functionFlow(returns, this.t.type(returns, fn));
    return ts.isBlock(fn.body) ? sub.block([...fn.body.statements], flow, new Map(env)) : sub.returning(fn.body, flow, new Map(env));
  }

  // The `try` part of `Effect.try`: a `() =>` thunk whose `throw`s become `.rejected`,
  // the single outcome `Js.Eff.tryCatch` maps.
  effectThunk(fnNode, env, node) {
    const fn = unwrap(fnNode);
    if (!fn || !(ts.isArrowFunction(fn) || ts.isFunctionExpression(fn)) || fn.parameters.length) {
      throw this.t.fail(fnNode, "a `() =>` thunk is expected here");
    }
    const sub = this.effScope(fn);
    sub.thunkReject = true;
    const returns = this.checker.getReturnTypeOfSignature(this.checker.getSignatureFromDeclaration(fn));
    const flow = sub.functionFlow(returns, this.t.type(returns, fn));
    const body = ts.isBlock(fn.body) ? sub.block([...fn.body.statements], flow, new Map(env)) : sub.returning(fn.body, flow, new Map(env));
    return `(do\n${body.map(l => `    ${l}`).join("\n")})`;
  }

  // The one callback shape phase 3 models: `() => declaredEffect(args)`, or a block whose
  // only statement is `return declaredEffect(args)`. Anything else can hide work before the
  // call, start several operations, or use the abort signal, none of which the sequential
  // oracle model reads. The call itself still goes through the normal `effects` policy path:
  // its signature, narrowing, argument conversion and history entry are the ones `await` uses.
  promiseOperation(fnNode, node, env, lines, member) {
    const fn = unwrap(fnNode);
    if (!fn || !(ts.isArrowFunction(fn) || ts.isFunctionExpression(fn))) {
      throw this.t.fail(fnNode, `\`Effect.${member}\` takes a zero-argument thunk whose body is one declared \`effects\` call`);
    }
    if (fn.parameters.length) {
      throw this.t.fail(fn, `\`Effect.${member}\` thunks that take an \`AbortSignal\` are not supported — interruption is outside the model`);
    }
    if (fn.asteriskToken || fn.modifiers?.some(m => m.kind === ts.SyntaxKind.AsyncKeyword)) {
      throw this.t.fail(fn, `\`Effect.${member}\` needs a plain zero-argument thunk returning one declared promise operation`);
    }
    let returned;
    if (ts.isBlock(fn.body)) {
      if (fn.body.statements.length !== 1 || !ts.isReturnStatement(fn.body.statements[0]) || !fn.body.statements[0].expression) {
        throw this.t.fail(fn.body, `\`Effect.${member}\`'s thunk must be exactly one declared \`effects\` call — extra statements or several operations are not supported`);
      }
      returned = fn.body.statements[0].expression;
    } else returned = fn.body;
    const call = unwrap(returned);
    if (!ts.isCallExpression(call)) {
      throw this.t.fail(fn.body, `\`Effect.${member}\`'s thunk must return one declared \`effects\` call directly`);
    }
    const effect = this.effectFor(unwrap(call.expression), call, env);
    if (!effect) {
      throw this.t.fail(call, `\`Effect.${member}\` only wraps a call listed under \`effects\` — the callback's other promise shapes are not supported`);
    }
    const signature = this.checker.getResolvedSignature(call);
    if (!signature) throw this.t.fail(call, `\`Effect.${member}\`'s declared operation has no resolved signature`);
    // `declareEffect` requires a Promise or Effect return. A service method returning an
    // Effect is not a promise operation, so say no plainly before the generic type failure.
    if (this.t.effectOf(signature.getReturnType(), call)) {
      throw this.t.fail(call, `\`Effect.${member}\` wraps a promise operation, not a service method that already returns an \`Effect\` — \`yield*\` that method instead`);
    }
    return this.effectCall(effect, signature, call, env, lines, true, member);
  }

  // `Effect.tryPromise({ try: () => declaredEffect(args), catch: u => new E(…) })`.
  // A rejection (or a synchronous throw before the promise exists) is the same oracle
  // answer an awaited outside call produces; `tryCatch` routes it through the typed mapper.
  // A mapper that itself throws stays a defect because its body is ordinary Effect code.
  effectTryPromise(args, node, env, lines) {
    if (args.length !== 1) throw this.t.fail(node, "`Effect.tryPromise` takes `{ try: () => …, catch: u => … }`");
    const arg = unwrap(args[0]);
    if (!ts.isObjectLiteralExpression(arg)) {
      throw this.t.fail(arg, "`Effect.tryPromise` without a `catch` maps to `UnknownError`, which is not a supported `TaggedError` — use `{ try, catch }`");
    }
    let tryFn, catchFn;
    for (const p of arg.properties) {
      if (!ts.isPropertyAssignment(p) || !ts.isIdentifier(p.name)) throw this.t.fail(p, "`Effect.tryPromise` takes `{ try: () => …, catch: u => … }`");
      if (p.name.text === "try") tryFn = p.initializer;
      else if (p.name.text === "catch") catchFn = p.initializer;
      else throw this.t.fail(p, `\`Effect.tryPromise\`'s \`${p.name.text}\` is not supported`);
    }
    if (!tryFn || !catchFn) throw this.t.fail(node, "`Effect.tryPromise` needs both `try` and `catch`");
    const operation = this.promiseOperation(tryFn, node, env, lines, "tryPromise");
    // The rejection mapper is deferred too. Its parameter and declarations are
    // execution-local, but an outer binding it closes over must not change after
    // the effect value is constructed.
    const unstable = this.unstablePromiseCapture([catchFn], env, catchFn);
    if (unstable) {
      const why = unstable.why;
      throw this.t.fail(node, `\`Effect.tryPromise\`'s rejection mapper captures \`${unstable.symbol.name}\`, which can change before the mapper runs — ${why}; capture only parameters, constants and pure values that stay unchanged while the effect exists`);
    }
    return `(Js.Eff.tryCatch ${operation} ${this.tryHandler(catchFn, env, node)})`;
  }

  // `Effect.try({ try: () => …, catch: u => new E(…) })` — one thrown failure, mapped to `_tag`d errors.
  effectTry(args, node, env, lines) {
    let tryFn, catchFn;
    if (args.length === 1) {
      const arg = unwrap(args[0]);
      if (ts.isObjectLiteralExpression(arg)) {
        for (const p of arg.properties) {
          if (!ts.isPropertyAssignment(p) || !ts.isIdentifier(p.name)) throw this.t.fail(p, "`Effect.try` takes `{ try: () => …, catch: u => … }`");
          if (p.name.text === "try") tryFn = p.initializer;
          else if (p.name.text === "catch") catchFn = p.initializer;
          else if (p.name.text === "finally") throw this.t.fail(p, "`Effect.try`'s `finally` is not supported yet — use a `try`/`finally` statement");
          else throw this.t.fail(p, `\`Effect.try\`'s \`${p.name.text}\` is not supported yet`);
        }
      } else tryFn = arg;
    }
    if (!tryFn) throw this.t.fail(node, "`Effect.try` takes `{ try: () => …, catch: u => … }` or a thunk");
    const body = this.effectThunk(tryFn, env, node);
    const handler = catchFn ? this.tryHandler(catchFn, env, node) : "(fun _ => Js.Eff.die)";
    return `(Js.Eff.tryCatch ${body} ${handler})`;
  }

  // `catch: u => new E(…)` — the thrown value mapped to a typed failure.
  tryHandler(fnNode, env, node) {
    const fn = unwrap(fnNode);
    if (!fn || !(ts.isArrowFunction(fn) || ts.isFunctionExpression(fn)) || fn.parameters.length !== 1 || !ts.isIdentifier(fn.parameters[0].name)) {
      throw this.t.fail(fnNode, "`Effect.try`'s `catch` is a `u => new TaggedError(…)` function");
    }
    const returns = this.checker.getReturnTypeOfSignature(this.checker.getSignatureFromDeclaration(fn));
    const [out] = this.t.failureEntries(returns, fn);
    if (!out) throw this.t.fail(fn, "`Effect.try`'s `catch` must produce a `TaggedError`");
    const sub = this.effScope(fn);
    sub.caughtExtras.add(this.symbol(fn.parameters[0].name));
    const lean = `e_${fn.parameters[0].name.text}`;
    const inner = new Map(env);
    inner.set(this.symbol(fn.parameters[0].name), { lean, exn: true });
    const flow = { ...sub.functionFlow(returns, "_"), ret: v => [`Js.Eff.fail (Proofci.Effects.Failure.${out.ctor} ${v})`] };
    const body = ts.isBlock(fn.body) ? sub.block([...fn.body.statements], flow, inner) : sub.returning(fn.body, flow, inner);
    return `(fun (${lean} : Js.Exn) => do\n${body.map(l => `    ${l}`).join("\n")})`;
  }

  // A sync callback inside a combinator (`map`, `zipWith`, predicates): same shape as
  // `callback`, but in a fresh scope where `yield*` isn't allowed and `throw` is a defect.
  syncCallback(arg, count, node, env) {
    const fn = unwrap(arg);
    if (!fn || !(ts.isArrowFunction(fn) || ts.isFunctionExpression(fn))) throw this.t.fail(arg, "only an inline function is supported here for now");
    if (fn.parameters.length !== count) throw this.t.fail(fn, `this function must take exactly ${count} parameter${count === 1 ? "" : "s"} for now`);
    if (fn.modifiers?.some(m => m.kind === ts.SyntaxKind.AsyncKeyword)) throw this.t.fail(fn, "`async` is not supported yet");
    const sub = new Scope(this.t, fn);
    const inner = new Map(env);
    const params = fn.parameters.map(p => {
      if (!ts.isIdentifier(p.name) || p.initializer || p.dotDotDotToken) throw this.t.fail(p, "only plain parameters are supported for now");
      const lean = sub.rebind(this.symbol(p.name), inner);
      return `(${lean} : ${this.t.type(this.checker.getTypeAtLocation(p), p)})`;
    });
    const returns = this.checker.getReturnTypeOfSignature(this.checker.getSignatureFromDeclaration(fn));
    const flow = sub.functionFlow(returns, this.t.type(returns, fn));
    const body = ts.isBlock(fn.body) ? sub.block([...fn.body.statements], flow, inner) : sub.returning(fn.body, flow, inner);
    return [`fun ${params.join(" ")} => do`, ...this.indent(body)];
  }

  // `e => Effect` — `catchAll`'s handler: one arm per `TaggedError` in the handler's error type.
  failureCallback(arg, env, node) {
    const fn = unwrap(arg);
    if (!fn || !(ts.isArrowFunction(fn) || ts.isFunctionExpression(fn)) || fn.parameters.length !== 1 || !ts.isIdentifier(fn.parameters[0].name)) {
      throw this.t.fail(arg, "a `catch` handler is `(error) => …`");
    }
    const pSym = this.symbol(fn.parameters[0].name);
    const pType = this.checker.getTypeOfSymbolAtLocation(pSym, fn.parameters[0]);
    const entries = this.t.failureEntries(pType, fn);
    const sub = this.effScope(fn);
    const arms = entries.map(entry => {
      const v = this.fresh();
      const inner = new Map(env);
      inner.set(pSym, { lean: v });
      const body = this.effectBodyLines(sub, fn, inner);
      return `  | .${entry.ctor} ${v} => do\n${body.map(l => `    ${l}`).join("\n")}`;
    });
    return [`(fun (e : Proofci.Effects.Failure) => match e with`, ...arms, "  | rest => Js.Eff.fail rest)"].join("\n");
  }

  // `{ tag, fn }` handlers for `catchTag`/`catchTags`: each handler's parameter type gives the class.
  tagHandlers(pairs, env, node) {
    const arms = pairs.map(({ tag, fn }) => {
      const fn_ = unwrap(fn);
      if (!fn_ || !(ts.isArrowFunction(fn_) || ts.isFunctionExpression(fn_)) || fn_.parameters.length !== 1 || !ts.isIdentifier(fn_.parameters[0].name)) {
        throw this.t.fail(fn, "a `catchTag` handler is `(error) => …`");
      }
      const pSym = this.symbol(fn_.parameters[0].name);
      const pType = this.checker.getTypeOfSymbolAtLocation(pSym, fn_.parameters[0]);
      const entries = this.t.failureEntries(pType, fn_);
      const entry = entries.find(e => e.tag === tag);
      if (!entry) throw this.t.fail(node, `\`catchTag("${tag}")\` doesn't match the handler's \`TaggedError\``);
      const v = this.fresh();
      const inner = new Map(env);
      inner.set(pSym, { lean: v });
      const sub = this.effScope(fn_);
      const body = this.effectBodyLines(sub, fn_, inner);
      return `  | .${entry.ctor} ${v} => some (do\n${body.map(l => `    ${l}`).join("\n")})`;
    });
    const constructors = new Set([...this.t.failures.values()].map(item => item.ctor));
    const wildcard = constructors.size > new Set(arms.map(arm => arm.match(/^  \| \.([^ ]+)/)?.[1]).filter(Boolean)).size
      ? ["  | _ => none"] : [];
    // Close on the last line rather than a bare `)` at column zero, which line-based
    // declaration splitters would mistake for the start of a new command.
    const lines = [`(fun (e : Proofci.Effects.Failure) => match e with`, ...arms, ...wildcard];
    lines[lines.length - 1] += ")";
    return lines.join("\n");
  }

  // `mapError`'s `e => E2`, a sync callback whose result becomes the failure channel's value.
  errorMapper(arg, env, node) {
    const fn = unwrap(arg);
    if (!fn || !(ts.isArrowFunction(fn) || ts.isFunctionExpression(fn)) || fn.parameters.length !== 1 || !ts.isIdentifier(fn.parameters[0].name)) {
      throw this.t.fail(arg, "`Effect.mapError` takes a `e => TaggedError` function");
    }
    const pSym = this.symbol(fn.parameters[0].name);
    const pType = this.checker.getTypeOfSymbolAtLocation(pSym, fn.parameters[0]);
    const entries = this.t.failureEntries(pType, fn);
    const returns = this.checker.getReturnTypeOfSignature(this.checker.getSignatureFromDeclaration(fn));
    const out = this.t.failureEntries(returns, fn);
    if (out.length !== 1) throw this.t.fail(fn, "`Effect.mapError` must return one `TaggedError`, not a union");
    const sub = new Scope(this.t, fn);
    const arms = entries.map(entry => {
      const v = this.fresh();
      const inner = new Map(env);
      inner.set(pSym, { lean: v });
      const flow = { ...sub.functionFlow(returns, "_"), ret: value => [`Result.ok (Proofci.Effects.Failure.${out[0].ctor} ${value})`] };
      const body = ts.isBlock(fn.body) ? sub.block([...fn.body.statements], flow, inner) : sub.returning(fn.body, flow, inner);
      return `  | .${entry.ctor} ${v} => do\n${body.map(l => `    ${l}`).join("\n")}`;
    });
    return [`(fun (e : Proofci.Effects.Failure) => match e with`, ...arms, "  | rest => Result.ok rest)"].join("\n");
  }

  // `orElseFail(() => new E(…))` — a thunk whose result is the fallback failure.
  failProducer(arg, env, node) {
    const fn = unwrap(arg);
    if (!fn || !(ts.isArrowFunction(fn) || ts.isFunctionExpression(fn)) || fn.parameters.length) {
      throw this.t.fail(arg, "`Effect.orElseFail` takes a `() => TaggedError` thunk");
    }
    const returns = this.checker.getReturnTypeOfSignature(this.checker.getSignatureFromDeclaration(fn));
    const out = this.t.failureEntries(returns, fn);
    if (out.length !== 1) throw this.t.fail(fn, "`Effect.orElseFail` must produce one `TaggedError`, not a union");
    const sub = this.effScope(fn);
    const flow = { ...sub.functionFlow(returns, "_"), ret: v => [`Js.Eff.fail (Proofci.Effects.Failure.${out[0].ctor} ${v})`] };
    const inner = new Map(env);
    const body = ts.isBlock(fn.body) ? sub.block([...fn.body.statements], flow, inner) : sub.returning(fn.body, flow, inner);
    return `(fun _ => do\n${body.map(l => `    ${l}`).join("\n")})`;
  }

  // `() => Effect` — `orElse`'s fallback and `suspend`'s thunk.
  effThunk(fnNode, env, node) {
    const fn = unwrap(fnNode);
    if (!fn || !(ts.isArrowFunction(fn) || ts.isFunctionExpression(fn)) || fn.parameters.length) {
      throw this.t.fail(fnNode, "a `() => Effect` thunk is expected here");
    }
    const body = this.effectBodyLines(this.effScope(fn), fn, new Map(env));
    return `(do\n${body.map(l => `    ${l}`).join("\n")})`;
  }

  // `a => Effect` — the callback of `flatMap`, `tap`, `forEach` and friends.
  effCallbackText(arg, count, env, node) {
    const fn = unwrap(arg);
    if (!fn || !(ts.isArrowFunction(fn) || ts.isFunctionExpression(fn))) throw this.t.fail(arg, "only an inline function is supported here for now");
    if (fn.parameters.length !== count) throw this.t.fail(fn, `this function must take exactly ${count} parameter${count === 1 ? "" : "s"} for now`);
    if (fn.modifiers?.some(m => m.kind === ts.SyntaxKind.AsyncKeyword)) throw this.t.fail(fn, "`async` is not supported yet");
    const sub = this.effScope(fn);
    const inner = new Map(env);
    const params = fn.parameters.map(p => {
      if (!ts.isIdentifier(p.name) || p.initializer || p.dotDotDotToken) throw this.t.fail(p, "only plain parameters are supported for now");
      const lean = sub.rebind(this.symbol(p.name), inner);
      return `(${lean} : ${this.t.type(this.checker.getTypeAtLocation(p), p)})`;
    });
    const body = this.effectBodyLines(sub, fn, inner);
    return [`fun ${params.join(" ")} => do`, ...this.indent(body)];
  }

  // Sequential `Effect.all`: an array of effects, or a `{ key: Effect }` record literal — the
  // record's values run in order and the record is rebuilt from the results.
  effectAll(args, node, env, lines) {
    const arg = args[0] && unwrap(args[0]);
    if (args.length !== 1 || !arg) throw this.t.fail(node, "`Effect.all` takes one array or `{ key: Effect }` record");
    if (ts.isArrayLiteralExpression(arg)) {
      const elements = arg.elements.map(e => this.eff(e, env, lines));
      return `(Js.Eff.all [${elements.join(", ")}])`;
    }
    if (this.isArray(arg)) throw this.t.fail(node, "`Effect.all` takes an array literal of `Effect`s for now");
    if (!ts.isObjectLiteralExpression(arg) || !arg.properties.length) {
      throw this.t.fail(node, "`Effect.all` takes an array of `Effect`s or a `{ key: Effect }` record literal");
    }
    const binds = [];
    const parts = arg.properties.map(p => {
      if (!ts.isPropertyAssignment(p) || !(ts.isIdentifier(p.name) || ts.isStringLiteral(p.name))) {
        throw this.t.fail(p, "`Effect.all` takes `{ key: Effect }` properties");
      }
      const b = this.fresh();
      binds.push(`let ${b} ← ${this.eff(p.initializer, env, lines)}`);
      return { name: p.name.text, bound: b, node: p.initializer };
    });
    // The record the effects make: each field's type is the `A` of its `Effect`
    // (the argument's record of `Effect`s isn't a translatable type itself).
    const fields = parts.map(p => {
      const made = this.t.effectOf(this.typeOf(p.node), p.node)?.a;
      if (!made) throw this.t.fail(p.node, "`Effect.all`'s record needs `Effect` properties");
      return { name: p.name, lean: this.t.type(made, p.node) };
    });
    const key = fields.map(f => `${f.name}:${f.lean}`).sort().join(",");
    if (!this.t.anonymous.has(key)) {
      const hash = createHash("sha256").update(key).digest("hex").slice(0, 10);
      const lean = `Proofci.Inline.R${hash}`;
      const lines_ = fields.map(f => `  ${name(f.name)} : ${f.lean}`);
      const text = [`structure ${lean} where`, ...lines_, "deriving DecidableEq, Repr"].join("\n");
      this.t.anonymous.set(key, { lean, kind: "record", fields: fields.map(f => f.name) });
      this.t.typeTexts.add(text);
      this.t.order.push(text);
      this.t.shaped.push({ type: this.typeOf(arg), node: arg });
    }
    const shape = this.t.anonymous.get(key);
    const ordered = shape.fields.map(f => parts.find(p => p.name === f).bound);
    return `(do\n${binds.map(l => `  ${l}`).join("\n")}\n  Result.ok (⟨${ordered.join(", ")}⟩ : _root_.${shape.lean}))`;
  }

  // `yield*` inside an `Effect` generator: an `Effect` is bound, a `TaggedError` fails, a
  // declared `Tag` asks for its service — an opaque `Js.Handle`, which `method:` effects call.
  yielding(node, env, lines) {
    if (!this.effMode) throw this.t.fail(node, "`yield*` is only supported inside `Effect` code (`Effect.gen`/`Effect.fn`)");
    if (!this.gen) throw this.t.fail(node, "`yield*` needs a generator — write it inside `Effect.gen(function* () {…})` or `Effect.fn`");
    if (!node.asteriskToken) throw this.t.fail(node, "only `yield*` is supported; a bare `yield` has no meaning in an `Effect` generator");
    if (!node.expression) throw this.t.fail(node, "`yield*` needs an `Effect`");
    const inner = unwrap(node.expression);
    // A tag before the `Effect` check: `Context.Service`/`Context.Tag` keys are `Effect`s
    // themselves — `yield* Tag` asks for the service, it doesn't run it.
    const tagged = this.t.serviceTagEntry(inner);
    if (tagged) {
      if (tagged.undeclared) {
        throw this.t.fail(node, `\`yield* ${inner.getText()}\` asks for the service \`${tagged.undeclared.name}\`, which \`effects\` doesn't list — add a \`service: ${tagged.key}\` entry`);
      }
      this.t.noteEffects([tagged.entry.id]);
      return this.bind(`(Js.Eff.pure ⟨${serviceHandle(tagged.entry.id)}⟩ : Proofci.Effects.Eff Js.Handle)`, lines);
    }
    const type = this.typeOf(inner);
    if (this.t.effectOf(type, inner)) {
      const callee = ts.isCallExpression(inner) ? unwrap(inner.expression) : undefined;
      const member = callee && this.t.effectMember(callee);
      const app = this.eff(inner, env, lines);
      // `fail`/`die` produce no value: Lean can't infer their `α` — pin it to the body's.
      const bare = member && ["fail", "die", "dieMessage", "dieSync"].includes(member);
      return this.bind(bare ? `(${app} : Proofci.Effects.Eff ${this.effResult ?? "Unit"})` : app, lines);
    }
    if (this.t.taggedErrorOfType(type)) return this.bind(`(Js.Eff.fail ${this.t.failureTerm(inner, this, env, lines)} : Proofci.Effects.Eff ${this.effResult ?? "Unit"})`, lines);
    if (ts.isIdentifier(inner) || (ts.isPropertyAccessExpression(inner) && /^[A-Z]/.test(inner.name.text))) {
      const text = ts.isIdentifier(inner) ? inner.text : `${inner.expression.getText()}.${inner.name.text}`;
      throw this.t.fail(node, `\`yield* ${text}\` asks for a service — \`effects\` needs a \`service:\` entry for it, and only \`Context.Service\`/\`Context.Tag\` tags are supported`);
    }
    throw this.t.fail(node, "`yield*` is only supported on an `Effect`, a `Schema.TaggedError`/`Data.TaggedError` value, or a declared service tag");
  }

  // `const svc = yield* Tag` / `yield* Effect.service(Tag)`: the service the initializer asks
  // for, or undefined. Called before the value is converted so the service type is registered
  // as a `Js.Handle` before its type is read.
  serviceAskOf(init) {
    const inner = ts.isYieldExpression(init) && init.asteriskToken && init.expression ? unwrap(init.expression) : undefined;
    if (!inner) return undefined;
    if (ts.isCallExpression(inner)) {
      const member = this.t.effectMember(unwrap(inner.expression));
      return member === "service" && inner.arguments.length ? this.t.serviceTagEntry(inner.arguments[0]) : undefined;
    }
    return this.t.serviceTagEntry(inner);
  }

  // The `effects` entry for a call, if the policy lists it. A project function is named by its
  // file and name, a package function by the module it is imported from.
  effectFor(callee, node, env) {
    if (ts.isPropertyAccessExpression(callee) && this.t.methodEffects.size) {
      // A variable bound by `yield* Tag` is that service: `svc.m(...)` is the listed
      // `Tag#m` effect. The env mark names the tag — the service's own type name needn't.
      const recv = unwrap(callee.expression);
      const marked = ts.isIdentifier(recv) && env?.get(this.symbol(recv))?.service;
      if (marked) {
        const key = `${marked}#${callee.name.text}`;
        if (this.t.methodEffects.has(key)) return { key, entry: this.t.methodEffects.get(key), receiver: callee.expression, owner: marked };
        throw this.t.fail(node, `\`${marked}#${callee.name.text}\` is a call on the service \`${marked}\`, which \`effects\` doesn't list — add a \`method: ${marked}#${callee.name.text}\` entry`);
      }
      const type = this.checker.getTypeAtLocation(callee.expression);
      const owner = type.flags & ts.TypeFlags.Object ? this.t.handleOf(type) : undefined;
      const key = owner && `${owner}#${callee.name.text}`;
      if (key && this.t.methodEffects.has(key)) return { key, entry: this.t.methodEffects.get(key), receiver: callee.expression, owner };
    }
    if (!ts.isIdentifier(callee)) {
      if (this.t.otherEffects.length && ts.isPropertyAccessExpression(callee)) {
        throw this.t.fail(node, "a call through an object or a function-typed parameter would be an `effects` entry of the `method` or `param` form, which needs handle and function types, and isn't supported yet");
      }
      return undefined;
    }
    let symbol = this.checker.getSymbolAtLocation(callee);
    if (!symbol) return undefined;
    const outside = this.outsideName(callee);
    if (symbol.flags & ts.SymbolFlags.Alias) symbol = this.checker.getAliasedSymbol(symbol);
    const declaration = symbol.valueDeclaration ?? symbol.declarations?.[0];
    if (declaration && !declaration.getSourceFile().isDeclarationFile) {
      const text = ts.isFunctionDeclaration(declaration) ? declaration.name?.text
        : ts.isVariableDeclaration(declaration) && ts.isIdentifier(declaration.name) ? declaration.name.text : undefined;
      const file = relative(this.t.root, realpathSync(declaration.getSourceFile().fileName)).split(sep).join("/");
      const key = text && `${file}::${text}`;
      if (key && this.t.effects.has(key)) return { key, entry: this.t.effects.get(key) };
    }
    return outside && this.t.effects.has(outside) ? { key: outside, entry: this.t.effects.get(outside) } : undefined;
  }

  // Rebinding and in-place writes across the program, with simple lexical aliases shared
  // both ways. A rebinding is not an alias write (`alias = next` does not change
  // the object an earlier alias still points at); a write through `alias.field` is.
  writeAnalysis() {
    let found = this.t.promiseWrites;
    if (found) return found;
    const written = new Set();
    const mutated = new Set();
    const edges = new Map();
    const link = (a, b) => {
      if (!a || !b || a === b) return;
      if (!edges.has(a)) edges.set(a, new Set());
      if (!edges.has(b)) edges.set(b, new Set());
      edges.get(a).add(b);
      edges.get(b).add(a);
    };
    const referenceRoot = node => {
      for (;;) {
        node = unwrap(node);
        if (ts.isPropertyAccessExpression(node) || ts.isElementAccessExpression(node) || ts.isNonNullExpression(node)
          || ts.isAsExpression(node) || ts.isSatisfiesExpression(node) || ts.isTypeAssertionExpression(node)) {
          node = node.expression;
          continue;
        }
        return node;
      }
    };
    const rootSymbol = node => {
      const root = referenceRoot(node);
      return ts.isIdentifier(root) ? this.symbol(root) : undefined;
    };
    const sharesReference = node => {
      const type = this.checker.getTypeAtLocation(node);
      return this.t.mayBeObject(type) || Boolean(type.flags & ts.TypeFlags.AnyOrUnknown);
    };
    const objectMutationTarget = node => {
      if (!ts.isCallExpression(node)) return undefined;
      const callee = unwrap(node.expression);
      if (!ts.isPropertyAccessExpression(callee)) return undefined;
      const receiver = unwrap(callee.expression);
      if (!ts.isIdentifier(receiver)) return undefined;
      const method = callee.name.text;
      if (receiver.text === "Object" && ["assign", "defineProperties", "defineProperty", "freeze", "preventExtensions", "seal", "setPrototypeOf"].includes(method)) {
        return node.arguments[0];
      }
      if (receiver.text === "Reflect" && ["defineProperty", "deleteProperty", "set", "setPrototypeOf"].includes(method)) {
        return node.arguments[0];
      }
      return undefined;
    };
    const noteWrite = (target, mutatingCall = false) => {
      if (mutatingCall) {
        const symbol = rootSymbol(target);
        if (symbol) mutated.add(symbol);
        return;
      }
      const found = assignmentParts(target);
      for (const identifier of found.bindings) {
        const symbol = this.symbol(identifier);
        if (symbol) written.add(symbol);
      }
      for (const target of found.mutations) {
        const symbol = rootSymbol(target);
        if (symbol) mutated.add(symbol);
      }
    };
    const walk = node => {
      const write = writeTarget(node) ?? objectMutationTarget(node);
      if (write) noteWrite(write, ts.isCallExpression(node));
      if (ts.isDeleteExpression(node)) noteWrite(node.expression, true);
      if ((ts.isForInStatement(node) || ts.isForOfStatement(node)) && !ts.isVariableDeclarationList(node.initializer)) {
        noteWrite(node.initializer);
      }
      if (ts.isVariableDeclaration(node) && ts.isIdentifier(node.name) && node.initializer && sharesReference(node.initializer)) {
        link(this.symbol(node.name), rootSymbol(node.initializer));
      }
      if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.EqualsToken && ts.isIdentifier(unwrap(node.left)) && sharesReference(node.right)) {
        link(this.symbol(unwrap(node.left)), rootSymbol(node.right));
      }
      ts.forEachChild(node, walk);
    };
    for (const file of this.t.program.getSourceFiles()) {
      if (!file.isDeclarationFile) walk(file);
    }
    const reached = new Set(mutated);
    const queue = [...mutated];
    for (let at = 0; at < queue.length; at += 1) {
      for (const next of edges.get(queue[at]) ?? []) {
        if (!reached.has(next)) {
          reached.add(next);
          queue.push(next);
        }
      }
    }
    found = { written, mutated: reached };
    this.t.promiseWrites = found;
    return found;
  }

  promiseCaptureSymbols(nodes, boundary = undefined) {
    const captures = new Map();
    const inside = declaration => boundary && declaration.getSourceFile() === boundary.getSourceFile()
      && declaration.pos >= boundary.pos && declaration.end <= boundary.end;
    const walk = node => {
      if (ts.isTypeNode(node)) return;
      if (ts.isIdentifier(node)) {
        const parent = node.parent;
        const propertyName = (ts.isPropertyAccessExpression(parent) && parent.name === node)
          || (ts.isPropertyAssignment(parent) && parent.name === node);
        if (!propertyName) {
          const symbol = this.symbol(node);
          const declaration = symbol && (symbol.valueDeclaration ?? symbol.declarations?.[0]);
          if (symbol && !captures.has(symbol) && !(declaration && inside(declaration))) captures.set(symbol, node);
        }
      }
      ts.forEachChild(node, walk);
    };
    nodes.filter(Boolean).forEach(walk);
    return captures;
  }

  primitiveCapture(type) {
    if (!type || type.flags & ts.TypeFlags.AnyOrUnknown) return false;
    return !this.t.mayBeObject(type);
  }

  opaqueCapture(type) {
    if (!type || type.isUnion()) return false;
    const bare = this.checker.getNonNullableType(type);
    return Boolean(bare.flags & ts.TypeFlags.Object && this.t.handlesAllowed() && this.t.handleOf(bare));
  }

  stableTaggedErrorReference(declaration, state) {
    for (const member of declaration.members) {
      if (ts.isClassStaticBlockDeclaration(member) || ts.isConstructorDeclaration(member)
          || member.modifiers?.some(m => m.kind === ts.SyntaxKind.StaticKeyword)) return false;
      const captures = this.promiseCaptureSymbols([member], member);
      for (const [captured, captureUse] of captures) {
        if (state.visiting.has(captured) || this.captureProblem(captured, captureUse, state)) return false;
      }
    }
    return true;
  }

  stableFunctionClosure(fn, state) {
    const captures = this.promiseCaptureSymbols([...fn.parameters, fn.body].filter(Boolean), fn);
    for (const [captured, captureUse] of captures) {
      if (state.visiting.has(captured) || this.captureProblem(captured, captureUse, state)) return false;
    }
    return true;
  }

  // A function or constructor reference is stable only when its binding is stable
  // and every binding its deferred execution can reach is stable too. Memoize the
  // answer per callable: helper DAGs share subgraphs, and rewalking those shares
  // once per incoming edge is exponential. Cycles stay refused; when one is met,
  // every reference on the path is unstable because the recursive result is not a
  // plain acyclic closure the model can reason about.
  stableReference(symbol, use, state) {
    if (state.visiting.has(symbol)) return false;
    const memoized = state.memo.get(symbol);
    if (memoized !== undefined) return memoized;
    const remember = result => {
      state.memo.set(symbol, result);
      return result;
    };
    const declaration = symbol.valueDeclaration ?? symbol.declarations?.[0];
    if (!declaration) return remember(false);
    if (declaration.getSourceFile().isDeclarationFile) {
      const type = this.checker.getTypeOfSymbolAtLocation(symbol, use);
      if (!type.getCallSignatures().length && !type.getConstructSignatures().length) return remember(false);
      const writes = this.writeAnalysis();
      if (writes.written.has(symbol) || writes.mutated.has(symbol)) return remember(false);
      return remember(this.t.program.isSourceFileDefaultLibrary(declaration.getSourceFile()));
    }
    const writes = this.writeAnalysis();
    if (writes.written.has(symbol) || writes.mutated.has(symbol)) return remember(false);
    const type = this.checker.getTypeOfSymbolAtLocation(symbol, use);
    if (!type.getCallSignatures().length && !type.getConstructSignatures().length) return remember(false);
    state.visiting.add(symbol);
    let result = false;
    try {
      if (ts.isClassDeclaration(declaration)) {
        result = Boolean(this.t.taggedErrorOf(declaration)) && this.stableTaggedErrorReference(declaration, state);
      } else {
        const fn = ts.isFunctionDeclaration(declaration) ? this.t.implementation(declaration) : declaration;
        if (ts.isFunctionDeclaration(fn) && fn.body) {
          result = this.stableFunctionClosure(fn, state);
        } else if (ts.isVariableDeclaration(declaration) && declaration.initializer) {
          const list = declaration.parent;
          if (list && ts.isVariableDeclarationList(list) && (list.flags & ts.NodeFlags.Const)) {
            const initializer = unwrap(declaration.initializer);
            if (ts.isArrowFunction(initializer) || ts.isFunctionExpression(initializer)) {
              result = this.stableFunctionClosure(initializer, state);
            } else if (ts.isIdentifier(initializer)) {
              const target = this.symbol(initializer);
              result = Boolean(target && target !== symbol && this.stableReference(target, initializer, state));
            }
          }
        }
      }
    } finally {
      state.visiting.delete(symbol);
    }
    return remember(result);
  }

  availableCapture(declaration) {
    if (!declaration || declaration.getSourceFile().isDeclarationFile) return true;
    if (!ts.isVariableDeclaration(declaration)) return true;
    const list = declaration.parent;
    const statement = list?.parent;
    return Boolean(list && ts.isVariableDeclarationList(list) && (list.flags & ts.NodeFlags.Const)
      && statement && ts.isVariableStatement(statement) && ts.isSourceFile(statement.parent));
  }

  captureProblem(symbol, use, state) {
    const declaration = symbol.valueDeclaration ?? symbol.declarations?.[0];
    if (!declaration) {
      const type = this.checker.getTypeOfSymbolAtLocation(symbol, use);
      if (this.primitiveCapture(type) || this.opaqueCapture(type)) return undefined;
      return { why: "its declaration is outside the model" };
    }
    const writes = declaration.getSourceFile().isDeclarationFile ? undefined : this.writeAnalysis();
    if (writes && (writes.written.has(symbol) || writes.mutated.has(symbol))) {
      return { written: true, why: "a write in the program can change it" };
    }
    if (ts.isVariableDeclaration(declaration) && !this.t.program.isSourceFileDefaultLibrary(declaration.getSourceFile())) {
      const list = declaration.parent;
      if (!(list && ts.isVariableDeclarationList(list) && (list.flags & ts.NodeFlags.Const))) {
        return { written: true, why: "its binding is mutable" };
      }
    }
    const type = this.checker.getTypeOfSymbolAtLocation(symbol, use);
    const callable = type.getCallSignatures().length || type.getConstructSignatures().length
      || ts.isFunctionDeclaration(declaration) || ts.isClassDeclaration(declaration);
    if (callable) {
      if (this.stableReference(symbol, use, state)) return undefined;
      return { why: "its deferred closure can reach mutable state, a reference cycle, or an unsupported constructor" };
    }
    if (this.primitiveCapture(type) || this.opaqueCapture(type)) {
      if (state.env.has(symbol) || this.availableCapture(declaration)) return undefined;
      return { why: "it is not yet bound where the effect is constructed" };
    }
    return { why: "it is object data whose contents can change outside the model" };
  }

  unstablePromiseCapture(nodes, env, boundary = undefined) {
    const captures = this.promiseCaptureSymbols(nodes, boundary);
    const state = { visiting: new Set(), memo: new Map(), env };
    for (const [symbol, use] of captures) {
      const problem = this.captureProblem(symbol, use, state);
      if (problem) return { symbol, use, ...problem };
    }
    return undefined;
  }

  // `await f(args)` for a listed outside call: one step of the oracle, recorded in the history.
  // Inside `Effect.promise`/`tryPromise` (`promiseMember`), JavaScript evaluates the receiver
  // and arguments only when the thunk runs. The model cannot route a synchronous throw there
  // through the promise mapper (a project helper's throw is `.panic`, with no payload), so it
  // accepts only receiver/argument terms that need no monadic prelude: pure parameter/field/
  // literal data whose evaluation cannot throw or call user code. Anything that would bind a
  // computation is refused rather than silently hoisted out of the thunk.
  effectCall({ key, entry, receiver, owner }, signature, node, env, lines, wantApp = false, promiseMember = undefined) {
    const site = signature.declaration;
    if (signature.typeParameters?.length || signature.target || site?.typeParameters?.length) throw this.t.fail(node, `\`${key}\` is generic, so it can't be an effect yet`);
    if (site?.parameters.some(p => p.dotDotDotToken)) throw this.t.fail(node, `\`${key}\` takes a rest parameter, so it can't be an effect yet`);
    const found = this.checker.signatureToString(signature);
    const plain = text => text.replace(/\s+/g, " ").trim();
    if (entry.narrowed && !entry.call) throw this.t.fail(node, `\`${key}\`: narrowing \`any\` is only supported for entries of the \`call\` form`);
    if (entry.narrowed) {
      const problem = this.t.narrowProblem(entry);
      if (problem) throw this.t.fail(node, problem);
    }
    const listed = entry.narrowed ?? entry.signature;
    // A `service`/`method` signature may write `Effect<A, E>` where the compiler prints the
    // default `R` too (`Effect<A, E, never>`): the trailing `never` says nothing new.
    const effPlain = text => plain(text).replace(/, never(?=>)/g, "");
    if (plain(found) !== plain(listed) && effPlain(found) !== effPlain(listed)) {
      const hint = /\bany\b/.test(found) ? ", and narrowing `any` in an entry takes a `narrowed` signature" : "";
      throw this.t.fail(node, `\`${key}\` has the signature \`${found}\`, but \`effects\` lists \`${listed}\`${hint}`);
    }
    const parameters = signature.getParameters();
    if (node.arguments.length > parameters.length) throw this.t.fail(node, "too many arguments");
    const op = this.t.declareEffect(key, entry, signature, parameters, node, owner);
    const argLines = promiseMember ? [] : lines;
    const self = receiver ? [this.expression(receiver, env, argLines)] : [];
    const args = parameters.map((parameter, index) => {
      const argument = node.arguments[index];
      if (argument) return this.convert(argument, this.checker.getTypeOfSymbolAtLocation(parameter, node), env, argLines);
      if (!site.parameters[index].questionToken && !site.parameters[index].initializer) throw this.t.fail(node, "a missing argument");
      return "none";
    });
    if (promiseMember && argLines.length) {
      throw this.t.fail(node, `\`Effect.${promiseMember}\`'s operation receiver and arguments must be pure values — this expression needs a separate evaluation step that could change failure handling if moved outside the thunk`);
    }
    if (promiseMember) {
      const unstable = this.unstablePromiseCapture([receiver, ...node.arguments], env);
      if (unstable) {
        const why = unstable.why;
        throw this.t.fail(node, `\`Effect.${promiseMember}\`'s operation captures \`${unstable.symbol.name}\`, which can change before the promise runs — ${why}; capture only parameters, constants and pure values that stay unchanged while the effect exists`);
      }
    }
    this.t.noteEffects([entry.id]);
    args.unshift(...self);
    const arg = args.length === 0 ? "()" : args.length === 1 ? args[0] : `(${args.join(", ")})`;
    // An `Effect`-returning service method answers `Settled`: `settle` puts the typed
    // failure on the program's own failure channel, where `catchTag`/`catchFail` can see it.
    const callee = op.settled ? "callSettled" : "call";
    const app = `Proofci.Effects.${callee} .${op.lean} ${arg}`;
    return wantApp ? `(${app}${op.settled ? " >>= Js.Eff.settle" : ""})` : this.bind(`(${app}${op.settled ? " >>= Js.Eff.settle" : ""})`, lines);
  }

  bindCallback(method, callback, rest, lines) {
    const fresh = this.fresh();
    lines.push(`let ${fresh} ← Js.${method} (${callback[0]}`, ...callback.slice(1), `  ) ${rest}`);
    return fresh;
  }

  // An inline function, as lines of a Lean `fun`. JavaScript also passes the
  // index and the array, so taking more parameters than `count` isn't supported.
  callback(args, count, node, env) {
    const fn = args[0] && unwrap(args[0]);
    if (!fn || !(ts.isArrowFunction(fn) || ts.isFunctionExpression(fn))) throw this.t.fail(node, "only an inline function is supported here for now");
    if (fn.parameters.length !== count) throw this.t.fail(fn, `this function must take exactly ${count} parameter${count === 1 ? "" : "s"} for now`);
    if (fn.modifiers?.some(m => m.kind === ts.SyntaxKind.AsyncKeyword)) throw this.t.fail(fn, "`async` is not supported yet");
    const inner = new Map(env);
    const params = fn.parameters.map(p => {
      if (!ts.isIdentifier(p.name) || p.initializer || p.dotDotDotToken) throw this.t.fail(p, "only plain parameters are supported for now");
      const lean = this.rebind(this.symbol(p.name), inner);
      return `(${lean} : ${this.t.type(this.checker.getTypeAtLocation(p), p)})`;
    });
    const signature = this.checker.getSignatureFromDeclaration(fn);
    const returns = this.checker.getReturnTypeOfSignature(signature);
    const flow = this.functionFlow(returns, this.t.type(returns, fn));
    const body = ts.isBlock(fn.body) ? this.block([...fn.body.statements], flow, inner) : this.returning(fn.body, flow, inner);
    return [`fun ${params.join(" ")} => do`, ...this.indent(this.indent(body))];
  }

  math(method, node, env, lines) {
    const args = node.arguments.map(unwrap);
    if (ROUNDING[method] && args.length === 1) {
      const inner = args[0];
      if (this.t.doubles) {
        const f = { floor: "floor", ceil: "ceil", trunc: "trunc" }[method];
        if (ts.isBinaryExpression(inner) && inner.operatorToken.kind === ts.SyntaxKind.SlashToken) {
          const left = this.numeric(inner.left, env, lines);
          const right = this.numeric(inner.right, env, lines);
          const q = this.bind(`Js.Dbl.div ${left} ${right}`, lines);
          return this.bind(`Js.Dbl.math Core.F64.${f} ${q}`, lines);
        }
        return this.bind(`Js.Dbl.math Core.F64.${f} ${this.numeric(inner, env, lines)}`, lines);
      }
      if (ts.isBinaryExpression(inner) && inner.operatorToken.kind === ts.SyntaxKind.SlashToken) {
        const left = this.numeric(inner.left, env, lines);
        const right = this.numeric(inner.right, env, lines);
        return this.bind(`Js.${ROUNDING[method]} ${left} ${right}`, lines);
      }
      return this.numeric(inner, env, lines); // already a safe integer
    }
    if (this.t.doubles) {
      const f = { abs: "abs", round: "jsround", sign: "sign" }[method];
      if (f && args.length === 1) return this.bind(`Js.Dbl.math Core.F64.${f} ${this.numeric(args[0], env, lines)}`, lines);
      if ((method === "min" || method === "max") && args.length === 2) {
        return `(Js.Dbl.${method} ${this.numeric(args[0], env, lines)} ${this.numeric(args[1], env, lines)})`;
      }
    } else {
      if (method === "abs" && args.length === 1) return `(Js.abs ${this.numeric(args[0], env, lines)})`;
      if ((method === "min" || method === "max") && args.length === 2) {
        const left = this.numeric(args[0], env, lines);
        return `(Js.${method} ${left} ${this.numeric(args[1], env, lines)})`;
      }
    }
    throw this.t.fail(node, `\`Math.${method}\` is not supported`);
  }

  // `x` has the `bignumber.js` package's `BigNumber` type.
  isDec(node) { return bignumberTypeOf(ts, this.typeOf(node), this.checker, true); }

  // The Lean term for a `Result Js.Dec` holding the value `node` evaluates to.
  decArgOf(node, env, lines) {
    if (this.isDec(node)) return `(Result.ok ${this.expression(node, env, lines)})`;
    if (this.isNumber(node)) {
      if (this.t.doubles) {
        // A doubles-mode function holds its numbers as binary64: an integer
        // literal is still exact, anything else can't be trusted to be whole.
        const lit = this.t.literal(node);
        if (lit === undefined || !Number.isInteger(lit)) {
          throw this.t.fail(node, "a `BigNumber` argument can't come from a double — pass a `BigNumber`, a string or an integer");
        }
        return `Js.Dec.ofNum (Js.lit (${lit}))`;
      }
      return `Js.Dec.ofNum ${this.numeric(node, env, lines)}`;
    }
    if (this.isString(node)) return `Js.Dec.ofStr ${this.expression(node, env, lines)}`;
    throw this.t.fail(node, "a `BigNumber` argument must be a `BigNumber`, a `string` or an integer `number`");
  }

  // A `BigNumber.ROUND_*` constant or literal `0`–`8`, as a `Js.RMode`.
  decRmode(node) {
    this.t.bignumberVersion(node);
    const named = rmodeOf(ts, this.checker, node);
    if (named) return named;
    const lit = this.t.literal(node);
    if (Number.isInteger(lit) && lit >= 0 && lit <= 8) return RMODE_VALUES[lit];
    throw this.t.fail(node, "a `bignumber.js` rounding mode must be a `BigNumber.ROUND_*` constant or a literal `0`–`8`");
  }

  // An integer `number` argument (`places`, an exponent) as a Lean `Int`.
  decInt(node, env, lines, what) {
    if (!this.isNumber(node)) {
      throw this.t.fail(node, `the \`bignumber.js\` ${what} must be an integer \`number\``);
    }
    if (!this.t.doubles) return `(${this.valueOf(node, env, lines)})`;
    // A doubles-mode function holds its numbers as binary64: a literal integer
    // is still a Lean `Int`, and a computed one goes through `Js.Dbl.numOf`,
    // which fails on a non-integer where `bignumber.js` would reject it too.
    const literal = this.t.literal(node);
    if (literal !== undefined) {
      if (!Number.isInteger(literal)) {
        throw this.t.fail(node, `the \`bignumber.js\` ${what} must be an integer \`number\``);
      }
      return `(${literal})`;
    }
    return `(${this.bind(`Js.Dbl.numOf ${this.numeric(node, env, lines)}`, lines)}.val)`;
  }

  // `new BigNumber(x)` / `BigNumber(x)` — the constructor converts its argument.
  newBignumber(node, env, lines) {
    this.t.bignumberVersion(node);
    const args = node.arguments ?? [];
    if (args.length !== 1) throw this.t.fail(node, "the `new BigNumber` constructor is only supported with exactly one value");
    return this.bind(this.decArgOf(unwrap(args[0]), env, lines), lines);
  }

  // `x.m(...)`, `BigNumber.m(...)` and `MathBN.m(...)` — the modelled decimal
  // surface. Returns undefined when `callee` is none of those, refuses
  // unmodelled members with the stable codes.
  decCall(callee, node, env, lines) {
    if (!ts.isPropertyAccessExpression(callee)) return undefined;
    const recv = unwrap(callee.expression);
    if (ts.isIdentifier(recv)) {
      if (bignumberCtorOf(ts, this.checker, recv)) {
        this.t.bignumberVersion(node);
        const op = BN_STATICS[callee.name.text];
        if (!op) throw this.t.fail(node, refuseBignumber(callee.name.text));
        return this.decFold(op === "sum" ? "add" : op, callee.name.text, node, env, lines);
      }
      const mathbnClass = mathbnClassOf(ts, this.checker, recv);
      if (mathbnClass) {
        this.t.bignumberVersion(node);
        // The name means nothing — the method's own body must compute the op,
        // or the wrapper is refused (`convert` is pinned to medusa's source).
        const sem = mathbnSemantics(ts, mathbnClass, callee.name.text, this.checker);
        if (!sem) throw this.t.fail(node, `the \`MathBN.${callee.name.text}\` method is not supported yet`);
        if (sem.defaultsFrom >= 0 && node.arguments.length <= sem.defaultsFrom)
          throw this.t.fail(node, `the \`MathBN.${callee.name.text}\` call omits a defaulted operand — the wrapper's default is not modelled`);
        const op = sem.op;
        // The wrapper runs for real in the Node comparison, so its source file
        // must be reached too — an import of an unlisted file is replaced by a
        // stand-in and `MathBN.mult` would never execute.
        const file = mathbnClass.getSourceFile();
        const path = realpathSync(file.fileName);
        if (file.isDeclarationFile || !(path === this.t.repository || path.startsWith(this.t.repository + sep))) {
          throw this.t.fail(node, "the `MathBN` class is outside the translated package");
        }
        this.t.checkFile(file);
        return this.mathbn(op, callee.name.text, node, env, lines);
      }
    }
    if (!this.isDec(recv)) return undefined;
    this.t.bignumberVersion(node);
    const member = callee.name.text;
    const op = bignumberMethod(member);
    if (!op) throw this.t.fail(node, `the \`BigNumber.${member}\` method is not supported yet`);
    const a = this.expression(recv, env, lines);
    const args = node.arguments.map(unwrap);
    const arg = i => this.bind(this.decArgOf(args[i], env, lines), lines);
    const rm = i => `Js.RMode.${args[i] === undefined ? "halfUp" : this.decRmode(args[i])}`;
    switch (op) {
      case "add": case "sub": case "mul": case "div": case "mod": case "min": case "max":
        if (args.length !== 1) throw this.t.fail(node, `the \`BigNumber.${member}\` method takes one argument`);
        return this.bind(`Js.Dec.${op} ${a} ${arg(0)}`, lines);
      case "negated": case "abs":
        return this.bind(`Js.Dec.${op} ${a}`, lines);
      case "toStringDec":
        return this.bind(`Js.Dec.toStringDec ${a}`, lines);
      case "pow": {
        if (args.length < 1 || args.length > 2) throw this.t.fail(node, "`BigNumber.pow` takes an exponent");
        const lit = this.t.literal(args[0]);
        if (lit !== undefined && !Number.isInteger(lit)) throw this.t.fail(node, `the \`pow\` exponent ${lit} is not an integer — only whole-number exponents have an exact decimal model`);
        if (args[1] !== undefined) throw this.t.fail(node, "the `BigNumber.pow` modulus argument is not supported yet");
        return this.bind(`Js.Dec.pow ${a} ${this.decInt(args[0], env, lines, "exponent")}`, lines);
      }
      case "dp":
        // `x.decimalPlaces()` with no argument is a *getter*: it returns the
        // number of decimal places, not a rounded `BigNumber`.
        if (!args.length) throw this.t.fail(node, `the \`BigNumber.${member}\` no-argument getter is not supported yet`);
        return this.bind(`Js.Dec.dp ${a} ${this.decInt(args[0], env, lines, "places")} ${rm(1)}`, lines);
      case "integerValue":
        return this.bind(`Js.Dec.integerValue ${a} ${rm(0)}`, lines);
      case "toFixed":
        // `x.toFixed()` with no argument keeps every digit — `toString`, not
        // `toFixed(0)`.
        if (!args.length) return this.bind(`Js.Dec.toFixedAll ${a}`, lines);
        return this.bind(`Js.Dec.toFixed ${a} ${this.decInt(args[0], env, lines, "places")} ${rm(1)}`, lines);
      case "toNumber": {
        const d = this.bind(`Js.Dec.toNumber ${a}`, lines);
        return this.t.doubles ? d : this.bind(`Js.Dbl.numOf ${d}`, lines);
      }
      case "isZero": case "isNegative": case "isPositive": case "isInteger":
        return this.bind(`(Result.ok (Js.Dec.${op} ${a}))`, lines);
      case "eq": case "lt": case "le": case "gt": case "ge":
        if (args.length !== 1) throw this.t.fail(node, `the \`BigNumber.${member}\` method takes one argument`);
        return this.bind(`(Result.ok (Js.Dec.${op} ${a} ${arg(0)}))`, lines);
      case "neq":
        if (args.length !== 1) throw this.t.fail(node, `the \`BigNumber.${member}\` method takes one argument`);
        return this.bind(`(Result.ok (!(Js.Dec.eq ${a} ${arg(0)})))`, lines);
    }
    throw this.t.fail(node, `the \`BigNumber.${member}\` method is not supported yet`);
  }

  // `BigNumber.min(a, b, ...)` / `max` / `sum` over decimal operands.
  decFold(op, member, node, env, lines) {
    const args = node.arguments.map(unwrap);
    if (!args.length) throw this.t.fail(node, `the \`BigNumber.${member}\` static needs operands`);
    let v = this.bind(this.decArgOf(args[0], env, lines), lines);
    for (let i = 1; i < args.length; i++) {
      v = this.bind(`Js.Dec.${op} ${v} ${this.bind(this.decArgOf(args[i], env, lines), lines)}`, lines);
    }
    return v;
  }

  // `MathBN.m(...)`, medusa's totals wrapper — modelled where its class source
  // is visible (see `mathbnCtorOf`).
  mathbn(op, member, node, env, lines) {
    const args = node.arguments.map(unwrap);
    const arg = i => this.bind(this.decArgOf(args[i], env, lines), lines);
    if (op === "convert") {
      if (!args.length || args.length > 2) throw this.t.fail(node, "the `MathBN.convert` method takes a value and optional places");
      const v = arg(0);
      if (args[1] === undefined) return v;
      return this.bind(`Js.Dec.dp ${v} ${this.decInt(args[1], env, lines, "places")} Js.RMode.halfUp`, lines);
    }
    if (op.startsWith("fold-")) {
      const op_ = op.slice(5);
      if (!args.length) {
        if (op_ === "add") return this.bind(`Js.Dec.ofNum (Js.lit (0))`, lines);
        throw this.t.fail(node, `the \`MathBN.${member}\` method needs operands`);
      }
      let v = arg(0);
      for (let i = 1; i < args.length; i++) v = this.bind(`Js.Dec.${op_} ${v} ${arg(i)}`, lines);
      return v;
    }
    if (op.startsWith("pred-")) {
      if (args.length !== 2) throw this.t.fail(node, `the \`MathBN.${member}\` method takes two arguments`);
      return this.bind(`(Result.ok (Js.Dec.${op.slice(5)} ${arg(0)} ${arg(1)}))`, lines);
    }
    if (op === "wrap-abs") {
      if (args.length !== 1) throw this.t.fail(node, `the \`MathBN.${member}\` method takes one argument`);
      return this.bind(`Js.Dec.abs ${arg(0)}`, lines);
    }
    if (op === "wrap-mod") {
      if (args.length !== 2) throw this.t.fail(node, `the \`MathBN.${member}\` method takes two arguments`);
      return this.bind(`Js.Dec.mod ${arg(0)} ${arg(1)}`, lines);
    }
    if (op === "wrap-pow") {
      if (args.length !== 2) throw this.t.fail(node, `the \`MathBN.${member}\` method takes two arguments`);
      return this.bind(`Js.Dec.pow ${arg(0)} ${this.decInt(args[1], env, lines, "exponent")}`, lines);
    }
    throw this.t.fail(node, `the \`MathBN.${member}\` method is not supported yet`);
  }

  // The integer a number expression evaluates to.
  valueOf(node, env, lines) {
    const literal = this.t.literal(node);
    if (literal !== undefined) {
      this.t.number(literal, node);
      return literal < 0 ? `(${literal})` : `${literal}`;
    }
    return `${this.numeric(node, env, lines)}.val`;
  }

  // A Lean proposition for a boolean expression.
  condition(node, env, lines) {
    node = unwrap(node);
    if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.ExclamationToken) {
      return `¬(${this.condition(node.operand, env, lines)})`;
    }
    if (ts.isBinaryExpression(node)) {
      const op = node.operatorToken.kind;
      const unknownTest = this.unknownTest(node, env);
      if (unknownTest) return unknownTest;
      if (op === ts.SyntaxKind.InKeyword) {
        if (!this.isDict(node.right)) throw this.t.fail(node, "`in` is only supported on records of dynamic keys (`Record<string, V>`)");
        const key = this.dictKey(node.left, env, lines);
        return `${this.bind(`Js.recHas ${this.expression(node.right, env, lines)} ${key}`, lines)} = true`;
      }
      if (ORDER[op]) {
        if (this.isDec(node.left) || this.isDec(node.right)) {
          throw this.t.fail(node, "relational operators on `BigNumber` values coerce through `toString` — use `lt`/`lte`/`gt`/`gte` instead");
        }
        if (this.isString(node.left) && this.isString(node.right)) {
          const a = this.expression(node.left, env, lines), b = this.expression(node.right, env, lines);
          const swap = op === ts.SyntaxKind.GreaterThanToken || op === ts.SyntaxKind.LessThanEqualsToken;
          const lt = `Js.strLt ${swap ? b : a} ${swap ? a : b} = true`;
          return op === ts.SyntaxKind.LessThanToken || op === ts.SyntaxKind.GreaterThanToken ? lt : `¬(${lt})`;
        }
        if (this.isBigInt(node.left) && this.isBigInt(node.right)) {
          return `${this.expression(node.left, env, lines)} ${ORDER[op]} ${this.expression(node.right, env, lines)}`;
        }
        if (this.t.doubles && this.isNumber(node.left) && this.isNumber(node.right)) {
          const a = this.fOf(node.left, env, lines), b = this.fOf(node.right, env, lines);
          const rel = { [ts.SyntaxKind.LessThanToken]: `(${a}).lt (${b})`, [ts.SyntaxKind.LessThanEqualsToken]: `(${a}).le (${b})`,
            [ts.SyntaxKind.GreaterThanToken]: `(${b}).lt (${a})`, [ts.SyntaxKind.GreaterThanEqualsToken]: `(${b}).le (${a})` }[op];
          return `${rel} = true`;
        }
        return `${this.valueOf(node.left, env, lines)} ${ORDER[op]} ${this.valueOf(node.right, env, lines)}`;
      }
      if (op === ts.SyntaxKind.InstanceOfKeyword) {
        const left = unwrap(node.left), right = unwrap(node.right);
        const caught = this.caughtVariable(left);
        const state = caught && env.get(this.symbol(caught));
        if (state?.exn && ts.isIdentifier(right) && !this.isLocal(right)) {
          if (right.text === "Error") return "True";
          // A built-in error class is told apart by the `name` it gives its errors.
          if (BUILT_IN_ERRORS.test(right.text)) return `(${state.lean}.${name("name")} = ${this.text(right.text)})`;
        }
        throw this.t.fail(node, "`instanceof` is only supported on a caught error and `Error` or another built-in error class");
      }
      if (op === ts.SyntaxKind.AmpersandAmpersandToken || op === ts.SyntaxKind.BarBarToken) return this.logical(node, env, lines);
      const typeofTest = this.typeofUndefinedTest(node);
      if (typeofTest) {
        this.checkTypeofUndefined(typeofTest, node);
        // A binding typed exactly `undefined` is a Unit value, not an Option:
        // its test is constant rather than a match on a missing value.
        if (!this.typeOf(typeofTest.subject).isUnion()) return typeofTest.equal ? "true = true" : "false = true";
        const test = `Option.isNone ${this.expression(typeofTest.subject, env, lines)} = true`;
        return typeofTest.equal ? test : `¬(${test})`;
      }
      const matched = this.matchTest(node, env, lines);
      if (matched) return matched;
      if (op === ts.SyntaxKind.EqualsEqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsEqualsToken) {
        const test = this.equality(node, env, lines);
        return op === ts.SyntaxKind.EqualsEqualsEqualsToken ? test : `¬(${test})`;
      }
      // Loose equality only means something simple against `null`.
      if ((op === ts.SyntaxKind.EqualsEqualsToken || op === ts.SyntaxKind.ExclamationEqualsToken)
        && unwrap(node.right).kind === ts.SyntaxKind.NullKeyword) {
        const test = this.missing(node, env, lines);
        return op === ts.SyntaxKind.EqualsEqualsToken ? test : `¬(${test})`;
      }
      throw this.t.fail(node, "this operator is not supported");
    }
    if (this.isString(node)) return `${this.expression(node, env, lines)} ≠ []`;
    if (this.isNumber(node) && this.t.doubles) return `Js.Dbl.truthy (some ${this.expression(node, env, lines)}) = true`;
    if (this.isNumber(node)) return `${this.expression(node, env, lines)}.val ≠ 0`; // NaN never reaches here
    if (this.isBigInt(node)) return `${this.expression(node, env, lines)} ≠ 0`;
    if (this.isBoolean(node)) return `${this.expression(node, env, lines)} = true`;
    const type = this.typeOf(node);
    if (type.isUnion() && this.nullable(type)) return this.present(this.expression(node, env, lines), this.checker.getNonNullableType(type), node);
    if (this.alwaysTruthy(type, node)) throw this.t.fail(node, "this value is always truthy, so the test does nothing");
    throw this.t.fail(node, "truthiness of this type is not supported yet");
  }

  // Objects, arrays and enumerations are truthy whatever they hold: no tag is empty.
  alwaysTruthy(type, node) {
    if (this.isTupleType(type)) return true;
    const lean = this.leanOf(type, node);
    if (!lean || ["Js.Num", "Js.Str", "Bool", "Int", "Unit"].includes(lean)) return false;
    return !type.isUnion() || !this.nullable(type);
  }

  // A test on an optional value, by what its inner value's truth depends on.
  present(value, inner, node) {
    if (this.isTupleType(inner)) return `Option.isSome ${value} = true`;
    const lean = this.leanOf(inner, node);
    if (lean === "Js.Str") return `Js.truthyStr ${value} = true`;
    if (lean === "Js.Num") return `Js.truthyNum ${value} = true`;
    if (lean === "Js.Dbl") return `Js.Dbl.truthy ${value} = true`;
    if (lean === "Bool") return `Js.truthyBool ${value} = true`;
    if (lean === "Int") return `Js.truthyBig ${value} = true`;
    if (this.alwaysTruthy(inner, node)) return `Option.isSome ${value} = true`;
    throw this.t.fail(node, "truthiness of this type is not supported yet");
  }

  // `x == null`, or `x === null` where the type allows only that nullish value.
  missing(node, env, lines) {
    const left = unwrap(node.left), right = unwrap(node.right);
    const leftNull = this.isNull(left), rightNull = this.isNull(right);
    if (leftNull === rightNull) throw this.t.fail(node, "exactly one side of a null check must be the nullish literal");
    const operand = leftNull ? right : left;
    const other = leftNull ? left : right;
    const type = this.typeOf(operand);
    const kind = this.nothing(type);
    if (!kind) throw this.t.fail(node, "this kind of null check is not supported yet");
    const strict = node.operatorToken.kind === ts.SyntaxKind.EqualsEqualsEqualsToken || node.operatorToken.kind === ts.SyntaxKind.ExclamationEqualsEqualsToken;
    const wanted = this.isUndefined(other) ? "undefined" : "null";
    if (strict && kind === "both") throw this.t.fail(node, "`===` can't tell `null` from `undefined` here; use `== null`");
    if (strict && kind !== wanted) throw this.t.fail(node, "this null check is always false, because the type allows the other nullish value");
    return `Option.isNone ${this.expression(operand, env, lines)} = true`;
  }

  // `&&` and `||` as a test only ask whether the result is truthy, whatever the sides are.
  logical(node, env, lines) {
    if (this.splits(node)) {
      const fresh = this.fresh();
      lines.push(`let ${fresh} ← do`, ...this.indent(this.splitTest(node, env, onPath => [`Result.ok ${onPath}`])));
      return `${fresh} = true`;
    }
    const and = node.operatorToken.kind === ts.SyntaxKind.AmpersandAmpersandToken;
    if (this.mightNarrow(node.left)) {
      const narrowed = this.narrowing(node.left, env);
      if (narrowed) {
        const fresh = this.fresh();
        const arms = narrowed((onPath, next) => {
          if (and ? onPath : !onPath) {
            const inner = [];
            const right = this.condition(node.right, next, inner);
            return [...inner, `Result.ok (decide (${right}))`];
          }
          return [`Result.ok ${and ? "false" : "true"}`];
        });
        lines.push(`let ${fresh} ← do`, ...this.indent(arms));
        return `${fresh} = true`;
      }
    }
    const left = this.condition(node.left, env, lines);
    const inner = [];
    const right = this.condition(node.right, env, inner);
    if (!inner.length) return `(${left}) ${and ? "∧" : "∨"} (${right})`;
    // The right side only runs when the left side doesn't decide the result.
    const fresh = this.fresh();
    const rest = this.indent(this.indent([...inner, `Result.ok (decide (${right}))`]));
    const short = `Result.ok ${and ? "false" : "true"}`;
    lines.push(`let ${fresh} ← if ${left} then`, ...(and ? rest : [`    ${short}`]),
      "  else", ...(and ? [`    ${short}`] : rest));
    return `${fresh} = true`;
  }

  // Whether `a && b` / `a || b`'s left side can narrow a nullable variable or field
  // for the right side (`x === undefined || y`, `x !== null && y`, `x && y`, `!x || y`).
  mightNarrow(node) {
    node = unwrap(node);
    if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.ExclamationToken) {
      const inner = unwrap(node.operand);
      if (ts.isIdentifier(inner) && this.symbol(inner)) return this.nullable(this.declaredType(this.symbol(inner), inner));
      return this.isFieldPath(inner) && this.nullable(this.typeOf(inner));
    }
    if (ts.isIdentifier(node) && this.symbol(node)) return this.nullable(this.declaredType(this.symbol(node), node));
    if (this.isFieldPath(node)) return this.nullable(this.typeOf(node));
    if (!ts.isBinaryExpression(node)) return false;
    const op = node.operatorToken.kind;
    if (![ts.SyntaxKind.EqualsEqualsEqualsToken, ts.SyntaxKind.EqualsEqualsToken,
      ts.SyntaxKind.ExclamationEqualsEqualsToken, ts.SyntaxKind.ExclamationEqualsToken].includes(op)) return false;
    const [v, other] = this.isNull(node.right) ? [unwrap(node.left), node.right] : [unwrap(node.right), node.left];
    if (!this.isNull(other)) return false;
    const declared = ts.isIdentifier(v) && this.symbol(v) ? this.declaredType(this.symbol(v), v) : this.isFieldPath(v) ? this.typeOf(v) : undefined;
    return Boolean(declared && this.nullable(declared));
  }

  equality(node, env, lines) {
    const left = unwrap(node.left), right = unwrap(node.right);
    if (this.isNull(left) || this.isNull(right)) return this.missing(node, env, lines);
    if (this.mentionsTuple(this.typeOf(left)) || this.mentionsTuple(this.typeOf(right))) {
      throw this.t.fail(node, "`===`/`!==` on a tuple compares object identity, not value — compare elements instead");
    }
    if (this.isDec(left) || this.isDec(right)) {
      throw this.t.fail(node, "`===`/`!==` on a `BigNumber` compares object identity, not value — use `isEqualTo`/`isNotEqualTo` instead");
    }
    if (this.isNumber(left) && this.isNumber(right)) {
      if (this.t.doubles) return `(${this.fOf(left, env, lines)}).eq (${this.fOf(right, env, lines)}) = true`;
      return `${this.valueOf(left, env, lines)} = ${this.valueOf(right, env, lines)}`;
    }
    if ((this.isBoolean(left) && this.isBoolean(right)) || (this.isBigInt(left) && this.isBigInt(right))) {
      return `${this.expression(left, env, lines)} = ${this.expression(right, env, lines)}`;
    }
    // `undefined === 5` is false, so a possibly missing number compares as an Option.
    for (const [maybe, plain] of [[left, right], [right, left]]) {
      if (this.nullable(this.typeOf(maybe)) && this.isNumber(plain)) {
        if (this.t.doubles) {
          const a = this.fresh();
          return `(((${this.expression(maybe, env, lines)}).map (fun ${a} => ${a}.f.eq ${this.fOf(plain, env, lines)})).getD false)`;
        }
        return `${this.expression(maybe, env, lines)} = some ${this.expression(plain, env, lines)}`;
      }
    }
    const literal = [left, right].find(ts.isStringLiteralLike);
    const other = left === literal ? right : left;
    const otherType = this.narrowedType(other, env);
    if (literal && this.nullable(otherType)) {
      const plain = this.t.type(this.checker.getNonNullableType(this.storedType(other)), other) === "Js.Str";
      return `${this.expression(other, env, lines)} = some ${plain ? this.text(literal.text) : `.${ctor(literal.text)}`}`;
    }
    if (literal && this.t.type(this.checker.getNonNullableType(this.storedType(other)), other) !== "Js.Str") {
      return `${this.expression(other, env, lines)} = .${ctor(literal.text)}`;
    }
    if (this.isText(left) && this.isText(right)) {
      return `${this.expression(left, env, lines)} = ${this.expression(right, env, lines)}`;
    }
    const leftType = this.typeOf(left), rightType = this.typeOf(right);
    const inner = type => (this.nullable(type) ? this.checker.getNonNullableType(type) : type);
    const same = this.leanOf(inner(leftType), left);
    const comparable = same && same === this.leanOf(inner(rightType), right) && same !== "Js.Num"
      && (same === "Js.Str" || same === "Bool" || same === "Int" || (same.startsWith("_root_.") && this.t.shape(inner(leftType))?.kind === "enum"));
    if (comparable) {
      const a = this.expression(left, env, lines), b = this.expression(right, env, lines);
      const [leftKind, rightKind] = [this.nothing(leftType), this.nothing(rightType)];
      if (!leftKind && !rightKind) return `${a} = ${b}`;
      if (leftKind && !rightKind) return `${a} = some ${b}`;
      if (rightKind && !leftKind) return `${b} = some ${a}`;
      // Two missing values are only equal if they are the same nullish value.
      if (leftKind === rightKind && leftKind !== "both") return `${a} = ${b}`;
    }
    throw this.t.fail(node, "`===` is only supported on numbers, booleans and string-literal unions for now");
  }
}

// Lean derives `DecidableEq` for a type that holds itself directly but not through a `List` or an
// `Option`, so for a recursive type it is written out: one function for the type and one for each
// field type that holds it, all by structural recursion. A type with no finite value is refused:
// its Lean type would be empty, so anything would hold of it, while JavaScript can build one as a cycle.
// Decidable equality for inductive types that hold themselves or each other (`members`, the first naming
// the helpers), written out since Lean can't derive it through `List` or `Option`.
function recursiveEquality(members, fail) {
  const lean = members[0].lean;
  const selves = members.map(m => `_root_.${m.lean}`);
  const parts = text => {
    if (!text.startsWith("(")) return [text];
    const found = [];
    let depth = 0, start = 1;
    for (let i = 1; i < text.length; i++) {
      const c = text[i];
      if (c === "(") depth += 1;
      else if (c === ")" && depth > 0) depth -= 1;
      else if ((c === " " && depth === 0) || i === text.length - 1) {
        if (i > start) found.push(text.slice(start, i));
        start = i + 1;
      }
    }
    return found;
  };
  const holds = text => selves.includes(text) || (text.startsWith("(") && parts(text).some(holds));
  const form = text => {
    const [head, ...rest] = parts(text);
    if ((head === "List" || head === "Option") && rest.length === 1) return { head, item: rest[0] };
    const shown = text.replace(/_root_\./g, "");
    throw fail(null, `a recursive type that holds itself inside \`${shown}\` is not supported yet`);
  };
  const finite = new Set();
  for (let grew = true; grew;) {
    grew = false;
    for (const m of members) {
      if (finite.has(m.lean)) continue;
      const ok = text => selves.includes(text) ? finite.has(text.slice(7)) : !holds(text) || Boolean(form(text));
      if (m.shape.ctors.some(c => c.types.every(ok))) { finite.add(m.lean); grew = true; }
    }
  }
  if (members.some(m => !finite.has(m.lean))) throw fail(null, "a recursive type with no finite value is not supported");
  const helpers = [...selves];
  const decide = text => {
    if (!holds(text)) return "_root_.decEq";
    if (!helpers.includes(text)) { form(text); helpers.push(text); }
    return `${lean}.decEq_${helpers.indexOf(text)}`;
  };
  const differ = "isFalse (by intro e; injection e)";
  const compare = pairs => {
    if (!pairs.length) return ["isTrue rfl"];
    const hs = pairs.map((_, i) => `h${i}`);
    return [`match ${pairs.map(([t, a, b]) => `${decide(t)} ${a} ${b}`).join(", ")} with`,
      `| ${hs.map(h => `isTrue ${h}`).join(", ")} => isTrue (by subst ${hs.join(" ")}; rfl)`,
      ...pairs.map((_, i) => `| ${pairs.map((_, j) => (j === i ? "isFalse h" : "_")).join(", ")} => isFalse (by intro e; injection e; contradiction)`)];
  };
  const arm = (left, right, pairs) => [`  | ${left}, ${right} =>`, ...compare(pairs).map(l => `    ${l}`)];
  const vars = (ctor, v) => ctor.types.map((_, i) => `${v}${i}`).join(" ");
  const pattern = (ctor, v) => (ctor.types.length ? `.${ctor.name} ${vars(ctor, v)}` : `.${ctor.name}`);
  const body = text => {
    if (selves.includes(text)) {
      const shape = members[selves.indexOf(text)].shape;
      return shape.ctors.flatMap(c => shape.ctors.map(d => c === d
        ? arm(pattern(c, "a"), pattern(c, "b"), c.types.map((t, i) => [t, `a${i}`, `b${i}`]))
        : [`  | .${c.name}${c.types.length ? " .." : ""}, .${d.name}${d.types.length ? " .." : ""} => ${differ}`]).flat());
    }
    const f = form(text);
    if (f.head === "List") {
      return ["  | [], [] => isTrue rfl", ...arm("a0 :: a1", "b0 :: b1", [[f.item, "a0", "b0"], [text, "a1", "b1"]]),
        `  | [], _ :: _ => ${differ}`, `  | _ :: _, [] => ${differ}`];
    }
    return ["  | none, none => isTrue rfl", ...arm("some a0", "some b0", [[f.item, "a0", "b0"]]),
      `  | none, some _ => ${differ}`, `  | some _, none => ${differ}`];
  };
  const defs = [];
  for (let i = 0; i < helpers.length; i++) {
    const lines = body(helpers[i]);
    defs.push(`def ${lean}.decEq_${i} : (x y : ${helpers[i]}) → Decidable (x = y)`, ...lines);
  }
  // Lean resolves a type inside its own declaration only by the name given there.
  const plain = text => selves.reduce((t, self, i) => t.split(self).join(members[i].lean), text);
  const declared = members.map(m => plain(m.shape.text).replace(/\nderiving DecidableEq, Repr$/, "\nderiving Repr"));
  return [...(members.length > 1 ? ["mutual", ...declared, "end"] : declared), "", "mutual", ...defs, "end", "",
    ...members.map((m, i) => `instance ${m.lean}.instDecidableEq : DecidableEq ${m.lean} := ${lean}.decEq_${i}`)].join("\n");
}

function leanString(value) {
  if (/^[\x20-\x21\x23-\x5b\x5d-\x7e]*$/.test(value)) return `(js!"${value}")`;
  const units = Array.from({ length: value.length }, (_, i) => value.charCodeAt(i));
  return `([${units.join(", ")}] : Js.Str)`;
}

export function findDeclaration(translator, target) {
  const [path, functionName] = target.split("::");
  const file = translator.program.getSourceFile(join(translator.root, path));
  if (!file) throw new Unsupported(`${path} does not exist`);
  const fns = file.statements.filter(s => ts.isFunctionDeclaration(s) && s.name?.text === functionName);
  const impl = fns.filter(s => s.body);
  // An overloaded `path::name` appears once per signature plus once for the
  // implementation; the implementation (the one with a body) is the target.
  if (impl.length) return impl[0];
  for (const statement of file.statements) {
    if (ts.isFunctionDeclaration(statement) && statement.name?.text === functionName) return statement;
    if (ts.isVariableStatement(statement)) {
      for (const declaration of statement.declarationList.declarations) {
        if (ts.isIdentifier(declaration.name) && declaration.name.text === functionName && translator.bodyOf(declaration)) return declaration;
      }
    }
  }
  throw new Unsupported(`\`${functionName}\` is not a top-level function in ${path}`);
}

export function translate({ root, module, targets, paths, repository, policyRoot, requireTypes, assumes, effects, stubs = true, contractStubs = false, includeCalleeSignatures = false }) {
  const resolved = policyRoot ? protectedPaths(policyRoot, repository) : paths;
  const translator = new Translator(root, targets, resolved, repository, assumes, effects);
  translator.requireTypes = Boolean(requireTypes);
  translator.contractStubs = contractStubs;
  let fatal = null;
  const failures = {};
  const names = {};
  const signatures = {};
  const calleeSignatures = {};
  const assumed = {};
  const effectsUsed = {};
  const argumentsRelied = {};
  const constantsRelied = {};
  const copySets = map => new Map([...map].map(([key, values]) => [key, new Set(values)]));
  for (const target of targets) {
    const snapshot = {
      ...translator.typeState(),
      functions: new Map(translator.functions), constants: new Map(translator.constants),
      assumed: new Map(translator.assumed), dblConstants: new Map(translator.dblConstants),
      assumedBy: copySets(translator.assumedBy), effectsBy: copySets(translator.effectsBy),
      argsBy: copySets(translator.argsBy), constsBy: copySets(translator.constsBy),
      purryInfo: new Map(translator.purryInfo), overloadNames: new Map(translator.overloadNames),
    };
    let declaration;
    try {
      declaration = findDeclaration(translator, target);
      const trigger = usesDoubles(declaration, translator.checker);
      translator.doubles = Boolean(trigger);
      translator.dblTrigger = trigger;
      if (translator.doubles && translator.isAsync(translator.bodyOf(declaration)))
        throw translator.fail(declaration, "real `number` arithmetic inside `async` isn't bridged yet — keep the awaited calls and do the numeric work in a plain function");
      names[target] = translator.declareFunction(declaration);
      signatures[target] = translator.signature(declaration);
      // Callees are emitted in the same translation unit, but they are not roots
      // of their own: numeric-mode inference is contextual, so translating a helper
      // as a second root can reject a use its caller accepts. Record their signatures
      // here, while the caller's mode is still the active one, for bridge generation.
      if (includeCalleeSignatures) {
        for (const [callee, entry] of translator.functions) {
          if (entry.pending || !callee.name || !ts.isIdentifier(callee.name)) continue;
          const signature = translator.signature(callee);
          const key = `${signature.file}::${signature.name}`;
          if (!calleeSignatures[key]) calleeSignatures[key] = signature;
        }
      }
      if (translator.dblTrigger) signatures[target].dbl = translator.dblTrigger;
      assumed[target] = [...translator.assumedBy.get(declaration) ?? []].sort();
      // `isAsync` covers Promise functions; an `Effect`-returning one relies on
      // effects too (its service lookups) — record what either kind used.
      if (translator.isAsync(translator.bodyOf(declaration)) || signatures[target]?.result?.kind === "effect") {
        effectsUsed[target] = [...translator.effectsBy.get(declaration) ?? []].sort();
        argumentsRelied[target] = [...translator.argsBy.get(declaration) ?? []].sort();
        constantsRelied[target] = [...translator.constsBy.get(declaration) ?? []].sort();
      }
    } catch (error) {
      if (!(error instanceof Unsupported)) throw error;
      failures[target] = withHint(error.message);
      translator.restoreTypeState(snapshot);
      translator.doubles = false;
      translator.functions = snapshot.functions;
      translator.assumed = snapshot.assumed;
      translator.constants = snapshot.constants;
      translator.dblConstants = snapshot.dblConstants;
      translator.assumedBy = snapshot.assumedBy;
      translator.effectsBy = snapshot.effectsBy;
      translator.argsBy = snapshot.argsBy;
      translator.constsBy = snapshot.constsBy;
      translator.purryInfo = snapshot.purryInfo;
      translator.overloadNames = snapshot.overloadNames;
      if (stubs && declaration) {
        const stubState = translator.typeState();
        try {
          names[target] = translator.stub(declaration);
        } catch (stubError) {
          if (!(stubError instanceof Unsupported)) throw stubError;
          translator.restoreTypeState(stubState);
          if (contractStubs) fatal ??= withHint(stubError.message);
        }
      }
    }
  }
  const header = ["import Aeneas", "import ProofciJs", ...(translator.usesWorld || translator.usesHandles ? ["import ProofciAsync"] : []), "", "open Aeneas Aeneas.Std Result", ""];
  // The world lists every effect any async function calls, so it comes after all types and before the code.
  const order = translator.usesWorld
    ? (() => {
      // A `method:` the current code never calls still belongs to the world it was
      // declared for: contracts name ops, and a removed call must not shrink `Op`
      // out from under them.
      for (const [key, entry] of translator.methodEffects) {
        const [tag, member] = key.split("#");
        const svcType = [...translator.serviceTypes].find(([, name]) => name === tag)?.[0];
        const prop = svcType && translator.checker.getPropertyOfType(svcType, member);
        const node = prop?.valueDeclaration ?? prop?.declarations?.[0];
        // A member can be a method signature or a function-typed property: go through
        // its type so `getSignatureFromDeclaration`'s requirements don't apply.
        const signature = node && translator.checker.getSignaturesOfType(
          translator.checker.getTypeOfSymbolAtLocation(prop, node), ts.SignatureKind.Call)[0];
        if (!signature) continue;
        // An uncalled member has no call site to take the numeric mode from; use the
        // mode its own declaration would translate under, not whichever target ran last.
        const doubles = translator.doubles;
        translator.doubles = usesDoubles(node, translator.checker);
        // Type names and shapes a failed `declareEffect` cached would dangle: restore
        // every cache it can touch, so a later method doesn't reuse an unemitted name.
        const caches = ["types", "dblTypes", "shaped", "typeOwners", "modeSpecificTypes", "leanNames", "anonymous", "taggedErrors", "order", "effectOps", "packages"]
          .map(f => [f, translator[f] instanceof Map ? new Map(translator[f]) : translator[f] instanceof Set ? new Set(translator[f]) : [...translator[f]]]);
        try { translator.declareEffect(key, entry, signature, signature.getParameters(), node, tag); }
        // A listed-but-uncalled member whose types can't be modelled simply stays out
        // of the world — refusing it is the call site's job, and contracts that name it
        // go stale on their own.
        catch { for (const [f, v] of caches) translator[f] = v; }
        finally { translator.doubles = doubles; }
      }
      return [...translator.order.filter(t => translator.typeTexts.has(t)), translator.worldBlock(), ...translator.order.filter(t => !translator.typeTexts.has(t))];
    })()
    : translator.order;
  const reached = [...translator.fileChecks.keys()];
  const packages = Object.fromEntries([...translator.packages.values()].filter(Boolean).map(p => [p.name, p.version]));
  const local = file => relative(translator.root, realpathSync(file));
  // Records can be used only inside a constant or a callback, so no signature shows them.
  const records = () => translator.shaped.flatMap(({ type, node }) => {
    try { return [translator.describe(type, node)]; } catch { return []; }
  });
  const effectList = [...translator.effectOps.values()].map(({ id, key, kind, narrowed, lean, params, returns, settled, schema }) => ({ id, call: key, kind, ...(narrowed ? { narrowed } : {}), lean, params, returns, ...(settled ? { settled } : {}), ...(schema ? { schema } : {}) }));
  // The `service:` entries the translation used — the Node stand-ins provide each tag.
  const serviceList = [...translator.serviceEntries.entries()].map(([tag, entry]) => ({ id: entry.id, service: entry.service, tag, handle: serviceHandle(entry.id) }));
  return { module, source: `${[...header, ...order.flatMap(d => [d, ""])].join("\n")}\n`, failures, names, fatal, signatures, ...(includeCalleeSignatures ? { calleeSignatures } : {}), assumed, effects: effectsUsed, argumentsRelied, constantsRelied, effectList, serviceList, packages, records: records(),
    files: reached.map(f => local(f.fileName)),
    imports: Object.fromEntries(reached.map(f => [local(f.fileName), imports(f, translator.program)])) };
}

// Where each import of a file leads, resolved the way the translation resolved it.
function imports(file, program) {
  const found = {};
  for (const statement of file.statements) {
    if (!statement.moduleSpecifier) continue;
    const specifier = statement.moduleSpecifier.text;
    const { resolvedModule } = ts.resolveModuleName(specifier, file.fileName, program.getCompilerOptions(), ts.sys);
    if (resolvedModule) found[specifier] = realpathSync(resolvedModule.resolvedFileName);
  }
  return found;
}

if (process.argv[1]?.endsWith("translate.mjs")) {
  const config = JSON.parse(readFileSync(process.argv[2], "utf8"));
  try {
    const { source, ...result } = translate(config);
    writeFileSync(join(config.out, `${config.module}.lean`), source);
    console.log(JSON.stringify(result));
  } catch (error) {
    if (!(error instanceof Unsupported)) throw error;
    console.log(JSON.stringify({ module: config.module, failures: Object.fromEntries(config.targets.map(t => [t, withHint(error.message)])), names: {} }));
  }
}
