// TypeScript to Core. A spike: it handles what the sample functions use and refuses
// the rest. It reads types only to choose `==` forms, so it knows nothing about Lean.
import ts from "../../typescript/node_modules/typescript/lib/typescript.js";
import { dirname, join, relative, sep } from "node:path";
import { realpathSync } from "node:fs";
import { createHazards } from "../../typescript/hazard.mjs";
import { parseRegex } from "../../typescript/regex.mjs";
import { remedaHelperFile } from "../../typescript/remeda.mjs";
import { effectMember, effectTypeOf, isEffectPackage } from "../../typescript/effect.mjs";

const OPS = { "+": "add", "-": "sub", "*": "mul", "<": "lt", "<=": "le", ">": "gt", ">=": "ge", "===": "eq", "!==": "ne", "/": "div", "%": "rem" };
const lean = s => JSON.stringify(s);
const PRELUDE = { map: "jsMap", filter: "jsFilter", reduce: "jsReduce", some: "jsSome" };
const bits = new DataView(new ArrayBuffer(8));
const num = x => {
  if (Number.isSafeInteger(x) && !Object.is(x, -0)) return `(F64.ofInt (${x}))`;
  bits.setFloat64(0, x);
  return `(F64.ofBits ${bits.getBigUint64(0)})`;
};
const MATH = { floor: "F64.floor", ceil: "F64.ceil", trunc: "F64.trunc", round: "F64.jsround", sign: "F64.sign", abs: "F64.abs" };
const UNITS = t => `[${[...Array(t.length).keys()].map(i => t.charCodeAt(i)).join(", ")}]`;
// Methods that lower to a built-in, by the receiver's type and the number of arguments.
const STRING_METHODS = {
  "startsWith/1": "startsWith", "endsWith/1": "endsWith", "includes/1": "strIncludes", "trim/0": "trim", "trimStart/0": "trimStart",
  "trimEnd/0": "trimEnd", "toLowerCase/0": "toLower", "toUpperCase/0": "toUpper", "slice/1": "sliceFrom", "slice/2": "slice",
  "indexOf/1": "strIndexOf", "lastIndexOf/1": "strLastIndexOf", "charAt/1": "charAt", "charCodeAt/1": "charCodeAt", "split/1": "split",
  "replace/2": "replace", "replaceAll/2": "replaceAll", "substring/2": "substring",
  "at/1": "atRel", "repeat/1": "strRepeat",
  "padStart/1": "padStart", "padStart/2": "padStart", "padEnd/1": "padEnd", "padEnd/2": "padEnd",
};
// `s.padStart(n)` pads with spaces.
const primArgs = (prim, args) => (prim.startsWith("pad") && args.length === 2 ? [...args, ".lit (.str [32])"] : args);
// A regular expression literal, or a `const` set to one; the translator refused the rest.
const regexOf = (checker, node) => {
  let e = node;
  while (ts.isParenthesizedExpression(e)) e = e.expression;
  if (ts.isIdentifier(e)) {
    const d = checker.getSymbolAtLocation(e)?.valueDeclaration;
    e = d && ts.isVariableDeclaration(d) ? d.initializer : undefined;
    while (e && ts.isParenthesizedExpression(e)) e = e.expression;
  }
  if (!e || !ts.isRegularExpressionLiteral(e)) return undefined;
  const cut = e.text.lastIndexOf("/");
  return parseRegex(e.text.slice(1, cut), e.text.slice(cut + 1));
};
const HOF = { map: "map", filter: "filter", some: "some", every: "every", find: "find", findIndex: "findIndex" };
const isSet = t => t.symbol?.name === "Set" || t.symbol?.name === "ReadonlySet";
const NUMBER_TESTS = { isFinite: "numFinite", isInteger: "numInteger", isSafeInteger: "numSafe", isNaN: "numNaN" };
const READS = new Set(["length", "join", "slice", "includes", "indexOf", "map", "filter", "some", "every", "find", "reduce", "forEach", "lastIndexOf", "at", "flat", "flatMap", "findIndex"]);
const ARRAY_METHODS = { "includes/1": "includes", "join/1": "join", "slice/1": "sliceFrom", "slice/2": "slice", "indexOf/1": "indexOfStr", "lastIndexOf/1": "lastIndexOfStr", "at/1": "atRel", "flat/0": "flat" };

// `eff` turns on the lowering of async functions to `CoreAsync` statements (see CoreAsync.lean): the
// outside calls it may await are listed there, as in the policy. Without it async code is lowered as it
// was in the first spike (jobs split at each `await`, for the interleaving experiments).
export function lower(root, targets, { paths, eff } = {}) {
  const files = [...new Set([...targets.map(t => join(root, t.split("::")[0])), ...(ts.sys.fileExists(join(root, "src/prelude.ts")) ? [join(root, "src/prelude.ts")] : [])])];
  const program = ts.createProgram(files, { strict: true, target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ESNext, moduleResolution: ts.ModuleResolutionKind.Bundler, noEmit: true, ...(paths ? { baseUrl: root, paths } : {}) });
  const checker = program.getTypeChecker();
  const isDict = n => {
    const t = checker.getApparentType(checker.getTypeAtLocation(n));
    return !checker.isArrayType(t) && !checker.getPropertiesOfType(t).length && Boolean(checker.getIndexInfoOfType(t, ts.IndexKind.String));
  };
  const hazards = eff ? createHazards(ts, checker, program, realpathSync(root)) : null;
  const effectByKey = new Map((eff?.effects ?? []).map(e => [e.call, e]));
  const asyncKeys = new Set();
  const done = new Map();
  const info = {};
  const queue = [];
  const fnKey = d => d.__name ? d.__name.replace(/\W/g, "_") : `${relative(root, d.getSourceFile().fileName).replace(/\.tsx?$/, "").replace(/\W/g, "_")}_${d.__top ?? d.name.text}`;
  const resolve = id => {
    let s = checker.getSymbolAtLocation(id);
    if (s && s.flags & ts.SymbolFlags.Alias) s = checker.getAliasedSymbol(s);
    return s;
  };

  const decls = new Map();
  const loopMeta = [];
  const lambdas = { count: 0 };
  const aliases = new Map();
  const classes = new Set();
  const extras = [];
  const parentOf = decl => decl.parent.heritageClauses?.[0]?.types[0].expression.getText();
  const classDecl = name => program.getSourceFiles().flatMap(f => f.statements.filter(s => ts.isClassDeclaration(s) && s.name?.text === name))[0];
  const preludeSym = m => {
    const f = program.getSourceFile(join(root, "src/prelude.ts"));
    const d = f.statements.find(s => ts.isFunctionDeclaration(s) && s.name.text === PRELUDE[m]);
    return d;
  };
  // A class is a table of methods, flattened so that a subclass lists what it inherits.
  function useClass(name) {
    if (classes.has(name)) return;
    classes.add(name);
    const c = classDecl(name), parent = c.heritageClauses?.[0]?.types[0].expression.getText();
    if (parent) useClass(parent);
    for (const m of c.members) {
      if (ts.isMethodDeclaration(m)) {
        m.__name = `${name}.${m.name.text}`; m.__this = true;
        aliases.set(m.__name, fnKey(m)); done.set(fnKey(m), null); queue.push(m);
      }
    }
    if (parent) for (const [k, v] of [...aliases]) {
      if (k.startsWith(`${parent}.`) && !aliases.has(`${name}.${k.slice(parent.length + 1)}`)) aliases.set(`${name}.${k.slice(parent.length + 1)}`, v);
    }
    const ctor = c.members.find(ts.isConstructorDeclaration);
    const initKey = `${name}.__init`;
    if (ctor) {
      ctor.__name = initKey; ctor.__this = true;
      aliases.set(initKey, fnKey(ctor)); done.set(fnKey(ctor), null); queue.push(ctor);
    } else if (parent && aliases.has(`${parent}.__init`)) aliases.set(initKey, aliases.get(`${parent}.__init`));
    const params = ctor ? ctor.parameters.map(p => p.name.text) : ["a", "b"];
    const tag = `[${[...name].map(x => x.charCodeAt(0)).join(", ")}]`;
    const newKey = `${name}_new`;
    aliases.set(`${name}.__new`, newKey);
    extras.push(`def ${newKey} : Fn := { params := [${params.map(lean).join(", ")}], body := [
    .set "this" (.record [("__class", .lit (.str ${tag}))]),
    ${aliases.has(initKey) ? `.expr (.call ${lean(initKey)} [.var "this", ${params.map(p => `.var ${lean(p)}`).join(", ")}]),\n    ` : ""}.ret (.var "this")] }`);
  }

  const isAsyncDecl = d => Boolean(d.modifiers?.some(m => m.kind === ts.SyntaxKind.AsyncKeyword));
  function lowerFn(decl) {
    const key = fnKey(decl);
    decls.set(key, decl);
    const effectMode = Boolean(eff) && Boolean(effectTypeOf(checker.getReturnTypeOfSignature(checker.getSignatureFromDeclaration(decl))));
    const asyncMode = Boolean(eff) && (isAsyncDecl(decl) || effectMode);
    if (asyncMode) {
      // Trusted: the sequential reading of an async function is only right if nothing in the process
      // can change what it reads after an await. One rule, shared with the translator.
      const found = hazards(decl);
      if (found.hazards.length) throw new Error(`${found.hazards[0].message}, so the function can't be read as if nothing else ran between its awaits`);
      asyncKeys.add(key);
    }
    const scope = new Map(); // symbol -> unique name
    const taken = new Set();
    const bind = (id) => {
      const s = checker.getSymbolAtLocation(id);
      let n = id.text, i = 1;
      while (taken.has(n)) n = `${id.text}_${i++}`;
      taken.add(n); scope.set(s, n);
      return n;
    };
    let lambdaCount = 0;
    const prelude = [], defaults = [];
    const inner = decl.__env ?? null;          // variables of the enclosing function
    const captured = new Set();                // mutable variables a lambda shares: they live in a scope object
    const capturedConst = new Set();           // `const` variables, copied when the lambda is made
    const isConst = d => ts.isVariableDeclaration(d) && (d.parent.flags & ts.NodeFlags.Const) !== 0;
    let hasLambda = false;
    // An arrow written in place as an array method's callback runs here and now, in this
    // function's variables, so it needs no closure.
    const isFnExpr = n => ts.isArrowFunction(n) || ts.isFunctionExpression(n);
    const isInlineCb = n => {
      const c = n.parent;
      if (!ts.isCallExpression(c) || !ts.isPropertyAccessExpression(c.expression)) return false;
      if ([...c.arguments].includes(n) && ["map", "flatMap", "catchTag"].includes(effectMember(ts, checker, c.expression) ?? "")) return true;
      if (c.arguments[0] !== n) return false;
      const m = c.expression.name.text;
      return (HOF[m] || m === "flatMap" || m === "reduce" || m === "forEach") && checker.isArrayType(checker.getTypeAtLocation(c.expression.expression));
    };
    const walk = (n, f) => { f(n); ts.forEachChild(n, c => walk(c, f)); };
    // A callback must not write outer variables: its writes wouldn't outlive the turn.
    const checkPure = cb => walk(cb.body, n => {
      const outer = id => { const d = resolve(id)?.valueDeclaration; return !d || !isInside(d, cb); };
      if (ts.isBinaryExpression(n) && ts.isAssignmentOperator(n.operatorToken.kind)) {
        const t = n.left;
        if (!ts.isIdentifier(t) || outer(t)) throw new Error("a callback that writes outside itself");
      }
      if ((ts.isPostfixUnaryExpression(n) || ts.isPrefixUnaryExpression(n)) && (n.operator === ts.SyntaxKind.PlusPlusToken || n.operator === ts.SyntaxKind.MinusMinusToken)) {
        if (!ts.isIdentifier(n.operand) || outer(n.operand)) throw new Error("a callback that writes outside itself");
      }
      if (ts.isCallExpression(n) && ts.isPropertyAccessExpression(n.expression) && ["push", "pop", "shift", "unshift", "splice", "sort", "reverse"].includes(n.expression.name.text)) {
        const r = n.expression.expression;
        if (!ts.isIdentifier(r) || outer(r)) throw new Error("a callback that writes outside itself");
      }
    });
    // `xs.push(v)` as a new array is the same as JavaScript only if nothing else holds `xs`.
    const ownedArray = sym => {
      const d = sym?.valueDeclaration;
      if (!d || !ts.isVariableDeclaration(d) || !d.initializer) return false;
      let init = d.initializer;
      while (ts.isAsExpression(init) || ts.isParenthesizedExpression(init) || ts.isSatisfiesExpression(init)) init = init.expression;
      const fresh = ts.isArrayLiteralExpression(init) || (ts.isNewExpression(init) && isSet(checker.getTypeAtLocation(init)));
      if (!fresh) return false;
      let ok = true;
      walk(decl.body, n => {
        if (!ts.isIdentifier(n) || n === d.name || resolve(n) !== sym) return;
        let u = n;
        while (ts.isParenthesizedExpression(u.parent) || ts.isAsExpression(u.parent) || ts.isNonNullExpression(u.parent)) u = u.parent;
        const p = u.parent;
        if (ts.isPropertyAccessExpression(p) && p.expression === u && (READS.has(p.name.text) || p.name.text === "push" || p.name.text === "add" || p.name.text === "has" || p.name.text === "size")) return;
        if (ts.isElementAccessExpression(p) && p.expression === u) {
          if (ts.isBinaryExpression(p.parent) && p.parent.left === p && ts.isAssignmentOperator(p.parent.operatorToken.kind)) ok = false;
          return;
        }
        if (ts.isReturnStatement(p) || ts.isSpreadElement(p)) return;
        if (ts.isForOfStatement(p) && p.expression === u) {
          walk(p.statement, m => { if (ts.isIdentifier(m) && resolve(m) === sym) ok = false; });
          return;
        }
        ok = false;
      });
      return ok;
    };
    // `r[k] = v` as a new record is the same as JavaScript only if nothing else holds `r`.
    const ownedRecord = sym => {
      const d = sym?.valueDeclaration;
      if (!d || !ts.isVariableDeclaration(d) || !d.initializer) return false;
      let init = d.initializer;
      while (ts.isAsExpression(init) || ts.isParenthesizedExpression(init) || ts.isSatisfiesExpression(init)) init = init.expression;
      if (!ts.isObjectLiteralExpression(init) || init.properties.length > 1 || (init.properties.length && !ts.isSpreadAssignment(init.properties[0]))) return false;
      let ok = true;
      walk(decl.body, n => {
        if (!ts.isIdentifier(n) || n === d.name || resolve(n) !== sym) return;
        let u = n;
        while (ts.isParenthesizedExpression(u.parent) || ts.isNonNullExpression(u.parent)) u = u.parent;
        const p = u.parent;
        if ((ts.isElementAccessExpression(p) || ts.isPropertyAccessExpression(p)) && p.expression === u) {
          if (ts.isBinaryExpression(p.parent) && p.parent.left === p && ts.isAssignmentOperator(p.parent.operatorToken.kind)
            && p.parent.operatorToken.kind !== ts.SyntaxKind.EqualsToken) ok = false;
          return;
        }
        if (ts.isReturnStatement(p) || ts.isSpreadAssignment(p)) return;
        if (ts.isBinaryExpression(p) && p.right === u && p.operatorToken.kind === ts.SyntaxKind.InKeyword) return;
        if (ts.isCallExpression(p) && p.arguments.length === 1 && p.arguments[0] === u && ts.isPropertyAccessExpression(p.expression)
          && ts.isIdentifier(p.expression.expression) && p.expression.expression.text === "Object" && ["keys", "values"].includes(p.expression.name.text)) return;
        ok = false;
      });
      return ok;
    };
    const visitCapt = n => {
      if (ts.isArrowFunction(n) && !isInlineCb(n)) {
        hasLambda = true;
        const look = m => {
          if (ts.isIdentifier(m)) {
            const s = checker.getSymbolAtLocation(m);
            const d = s?.valueDeclaration;
            if (d && !isInside(d, n) && d.getSourceFile() === decl.getSourceFile() && (ts.isVariableDeclaration(d) || ts.isParameter(d)) && isInside(d, decl)) {
              (isConst(d) ? capturedConst : captured).add(s);
              (n.__const ??= new Set()); if (isConst(d)) n.__const.add(s);
            }
          }
          ts.forEachChild(m, look);
        };
        look(n.body);
      }
      ts.forEachChild(n, visitCapt);
    };
    const isInside = (d, n) => d.pos >= n.pos && d.end <= n.end;
    if (decl.body) visitCapt(decl.body);
    const params = decl.parameters.map((p, i) => {
      if (ts.isIdentifier(p.name)) {
        const n = bind(p.name);
        if (p.initializer) defaults.push([n, p.initializer]);
        return n;
      }
      const arg = `arg${i}`;
      taken.add(arg);
      for (const e of p.name.elements) prelude.push(`.set ${lean(bind(e.name))} (.field (.var ${lean(arg)}) ${lean(e.name.text)})`);
      return arg;
    });
    const loops = [];
    let cbCount = 0, inForEach = false;
    const callback = (fn, count) => {
      const name = `${key}_cb${cbCount++}`;
      if (isFnExpr(fn)) {
        if (fn.parameters.length !== count || !fn.parameters.every(p => ts.isIdentifier(p.name) && !p.initializer)) throw new Error("a callback with this parameter shape");
        checkPure(fn);
        const params = fn.parameters.map(p => bind(p.name));
        const body = [];
        if (ts.isBlock(fn.body)) S(fn.body, body); else body.push(`.ret (${E(fn.body)})`);
        done.set(name, `def ${name} : Fn := { params := [${params.map(lean).join(", ")}], body := [${body.join(", ")}] }`);
        decls.set(name, null);
        return name;
      }
      if (ts.isIdentifier(fn) && count === 1) {
        const d = resolve(fn)?.valueDeclaration;
        if (d && ts.isFunctionDeclaration(d) && d.parameters.length === 1) {
          if (!done.has(fnKey(d))) { done.set(fnKey(d), null); queue.push(d); }
          const x = `__cb${cbCount}`;
          done.set(name, `def ${name} : Fn := { params := [${lean(x)}], body := [.ret (.call ${lean(fnKey(d))} [.var ${lean(x)}])] }`);
          decls.set(name, null);
          return name;
        }
      }
      throw new Error("a callback that isn't written in place");
    };
    const idOf = sym => ({ __sym: sym });
    const inLibrary = id => checker.getSymbolAtLocation(id)?.declarations?.some(d => program.isSourceFileDefaultLibrary(d.getSourceFile()));
    // Inert `Error` construction. This is the same positive grammar the typed
    // translator requires: primitive data, primitive composition and unshadowed
    // primitive conversions only; writes may initialize the fresh object but can
    // never reach user code. A throw of anything else is refused here rather
    // than given constructor semantics Core doesn't have.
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
    const unwrapError = node => {
      for (;;) {
        while (ts.isParenthesizedExpression(node)) node = node.expression;
        if (ts.isAsExpression(node) || ts.isSatisfiesExpression(node) || ts.isTypeAssertionExpression(node) || ts.isNonNullExpression(node)) {
          node = node.expression;
          continue;
        }
        return node;
      }
    };
    const errorSymbol = node => {
      let symbol = checker.getSymbolAtLocation(node);
      if (symbol && symbol.flags & ts.SymbolFlags.Alias) symbol = checker.getAliasedSymbol(symbol);
      return symbol;
    };
    const errorBuiltin = node => {
      const name = ts.isIdentifier(node) ? node.text
        : ts.isPropertyAccessExpression(node) && ts.isIdentifier(node.expression)
          && node.expression.text === "globalThis" ? node.name.text : undefined;
      if (!name || !/^(Aggregate|Range|Type|Syntax|Reference|URI|Eval)?Error$/.test(name)) return false;
      const declaration = errorSymbol(node)?.valueDeclaration;
      return Boolean(declaration) && program.isSourceFileDefaultLibrary(declaration.getSourceFile());
    };
    const errorHasDecorator = node => {
      let found = false;
      const walk = current => {
        if (found) return;
        if ((ts.getDecorators(current)?.length ?? 0) > 0) { found = true; return; }
        ts.forEachChild(current, walk);
      };
      walk(node);
      return found;
    };
    const errorParentDeclaration = expression => {
      const node = unwrapError(expression);
      const declaration = ts.isIdentifier(node) ? errorSymbol(node)?.valueDeclaration : undefined;
      return declaration && ts.isClassDeclaration(declaration) ? declaration : undefined;
    };
    const errorHasAccessor = (declaration, property, seen = new Set()) => {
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
        if (errorBuiltin(unwrapError(parent.expression))) continue;
        const parentDeclaration = errorParentDeclaration(parent.expression);
        if (!parentDeclaration || errorHasAccessor(parentDeclaration, property, seen)) return true;
      }
      return false;
    };
    const primitiveType = type => Boolean(type.flags
      & (ts.TypeFlags.StringLike | ts.TypeFlags.NumberLike | ts.TypeFlags.BooleanLike | ts.TypeFlags.BigIntLike
        | ts.TypeFlags.ESSymbolLike | ts.TypeFlags.Undefined | ts.TypeFlags.Null))
      || (type.isUnion() && type.types.every(primitiveType));
    const errorPrimitiveBinding = (node, constants) => {
      if (ts.isIdentifier(node) && node.text === "undefined" && inLibrary(node)) return true;
      const symbol = errorSymbol(node);
      const declaration = symbol?.valueDeclaration ?? symbol?.declarations?.[0];
      if (!symbol || !declaration) return false;
      const type = checker.getTypeOfSymbolAtLocation(symbol, node);
      if (!primitiveType(type)) return false;
      if (declaration.kind === ts.SyntaxKind.Parameter) return ts.isIdentifier(declaration.name);
      if (!ts.isVariableDeclaration(declaration) || !ts.isIdentifier(declaration.name)) return false;
      if (!(ts.getCombinedNodeFlags(declaration) & ts.NodeFlags.Const) || !declaration.initializer) return false;
      if (constants.has(symbol)) return constants.get(symbol);
      constants.set(symbol, false);
      const safe = !errorExpressionProblem(declaration.initializer, constants);
      constants.set(symbol, safe);
      return safe;
    };
    const errorConversionCall = node => {
      if (node.questionDotToken) return false;
      const callee = unwrapError(node.expression);
      return ts.isIdentifier(callee)
        && ["String", "Number", "Boolean", "BigInt", "Symbol"].includes(callee.text)
        && inLibrary(callee);
    };
    function errorExpressionProblem(node, constants) {
      node = unwrapError(node);
      if (ts.isBinaryExpression(node) && ts.isAssignmentOperator(node.operatorToken.kind)) return { kind: "write", node };
      if ((ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node))
        && [ts.SyntaxKind.PlusPlusToken, ts.SyntaxKind.MinusMinusToken].includes(node.operator)) return { kind: "write", node };
      if (ts.isStringLiteral(node) || ts.isNoSubstitutionTemplateLiteral(node) || ts.isNumericLiteral(node)
        || ts.isBigIntLiteral(node) || [ts.SyntaxKind.TrueKeyword, ts.SyntaxKind.FalseKeyword, ts.SyntaxKind.NullKeyword].includes(node.kind)) return null;
      const each = nodes => {
        for (const child of nodes) {
          const bad = errorExpressionProblem(child, constants);
          if (bad) return bad;
        }
        return null;
      };
      if (ts.isIdentifier(node)) return errorPrimitiveBinding(node, constants) ? null : { kind: "non-primitive value", node };
      if (ts.isTemplateExpression(node)) return each(node.templateSpans.map(span => span.expression));
      if (ts.isConditionalExpression(node)) return each([node.condition, node.whenTrue, node.whenFalse]);
      if (ts.isPrefixUnaryExpression(node)
        && [ts.SyntaxKind.PlusToken, ts.SyntaxKind.MinusToken, ts.SyntaxKind.TildeToken,
          ts.SyntaxKind.ExclamationToken, ts.SyntaxKind.TypeOfKeyword].includes(node.operator)) {
        return errorExpressionProblem(node.operand, constants);
      }
      if (ts.isBinaryExpression(node)) {
        if (!ERROR_INIT_OPERATORS.has(node.operatorToken.kind)) return { kind: "non-primitive value", node };
        return each([node.left, node.right]);
      }
      if (ts.isCallExpression(node)) {
        if (!errorConversionCall(node)) return { kind: "call", node };
        return each(node.arguments ?? []);
      }
      if (ts.isNewExpression(node)) return { kind: "call", node };
      return { kind: "non-primitive value", node };
    }
    const ownErrorWrite = (statement, instance, pure) => {
      if (!ts.isExpressionStatement(statement)) return false;
      const write = unwrapError(statement.expression);
      if (!ts.isBinaryExpression(write) || write.operatorToken.kind !== ts.SyntaxKind.EqualsToken) return false;
      const left = unwrapError(write.left);
      if (!ts.isPropertyAccessExpression(left) || unwrapError(left.expression).kind !== ts.SyntaxKind.ThisKeyword) return false;
      return !errorHasAccessor(instance, left.name.text) && pure(write.right);
    };
    const ownParameterWrite = (param, instance) => {
      const property = param.modifiers?.some(modifier => [
        ts.SyntaxKind.PublicKeyword, ts.SyntaxKind.PrivateKeyword, ts.SyntaxKind.ProtectedKeyword, ts.SyntaxKind.ReadonlyKeyword,
      ].includes(modifier.kind));
      if (!property) return true;
      return ts.isIdentifier(param.name) && !errorHasAccessor(instance, param.name.text);
    };
    const ownPrototypeReset = (statement, declaration) => {
      if (!ts.isExpressionStatement(statement)) return false;
      const call = unwrapError(statement.expression);
      if (!ts.isCallExpression(call) || call.arguments.length !== 2) return false;
      const callee = unwrapError(call.expression);
      if (!ts.isPropertyAccessExpression(callee) || callee.name.text !== "setPrototypeOf"
        || !ts.isIdentifier(callee.expression) || callee.expression.text !== "Object" || !inLibrary(callee.expression)) return false;
      if (unwrapError(call.arguments[0]).kind !== ts.SyntaxKind.ThisKeyword) return false;
      const prototype = unwrapError(call.arguments[1]);
      if (!ts.isPropertyAccessExpression(prototype) || prototype.name.text !== "prototype") return false;
      const owner = unwrapError(prototype.expression);
      return ts.isIdentifier(owner) && errorSymbol(owner)?.valueDeclaration === declaration;
    };
    const inertErrorConstructor = (node, seen = new Set(), instance = undefined) => {
      const callee = unwrapError(node.expression);
      if (errorBuiltin(callee)) return true;
      const declaration = ts.isIdentifier(callee) ? errorSymbol(callee)?.valueDeclaration : undefined;
      if (!declaration || !ts.isClassDeclaration(declaration) || seen.has(declaration)) return false;
      if (declaration.modifiers?.some(modifier => modifier.kind === ts.SyntaxKind.DeclareKeyword)) return false;
      if (errorHasDecorator(declaration)) return false;
      const constructed = instance ?? declaration;
      const checking = new Set(seen).add(declaration);
      const constants = new Map();
      const pure = arg => !arg || !errorExpressionProblem(arg, constants);
      const argumentsOk = (node.arguments ?? []).every(pure);
      const heritage = declaration.heritageClauses
        ?.filter(clause => clause.token === ts.SyntaxKind.ExtendsKeyword)
        .flatMap(clause => [...clause.types]) ?? [];
      const parentOk = heritage.every(parent =>
        errorBuiltin(unwrapError(parent.expression))
        || (ts.isIdentifier(unwrapError(parent.expression))
          && inertErrorConstructor({ expression: parent.expression }, checking, constructed)));
      return argumentsOk && parentOk && declaration.members.every(member => {
        if (ts.isConstructorDeclaration(member)) {
          return member.parameters.every(param => ts.isIdentifier(param.name) && pure(param.initializer) && ownParameterWrite(param, constructed))
            && (member.body?.statements ?? []).every(statement => {
              const call = ts.isExpressionStatement(statement) && ts.isCallExpression(statement.expression)
                && statement.expression.expression.kind === ts.SyntaxKind.SuperKeyword ? statement.expression : null;
              return Boolean(call) && call.arguments.every(pure)
                || ownErrorWrite(statement, constructed, pure)
                || ownPrototypeReset(statement, declaration);
            });
        }
        if ((ts.isPropertyDeclaration(member) || ts.isMethodDeclaration(member)
          || ts.isGetAccessorDeclaration(member) || ts.isSetAccessorDeclaration(member))
          && member.name && ts.isComputedPropertyName(member.name)) return false;
        if (ts.isPropertyDeclaration(member)) return !member.initializer || pure(member.initializer);
        return !ts.isClassStaticBlockDeclaration(member);
      });
    };
    // Built-in errors keep the translator's wider argument scan: data and pure
    // primitive computation may be stored in the thrown object, but writes,
    // arbitrary calls and object coercions can observe user code. The throw itself
    // is still one opaque `.throw`; this scan is what makes dropping the object sound.
    const ERROR_MUTATING = new Set(["push", "pop", "shift", "unshift", "reverse", "sort", "splice", "fill", "copyWithin", "set", "add", "delete", "clear"]);
    const errorWriteTarget = node => {
      if (ts.isBinaryExpression(node) && ts.isAssignmentOperator(node.operatorToken.kind)) return node.left;
      if ((ts.isPrefixUnaryExpression(node) || ts.isPostfixUnaryExpression(node))
        && [ts.SyntaxKind.PlusPlusToken, ts.SyntaxKind.MinusMinusToken].includes(node.operator)) return node.operand;
      if (ts.isCallExpression(node) && ts.isPropertyAccessExpression(unwrapError(node.expression))) {
        const callee = unwrapError(node.expression);
        if (ERROR_MUTATING.has(callee.name.text)) return callee.expression;
      }
      return undefined;
    };
    const errorCollection = type => ["Set", "ReadonlySet", "Map", "ReadonlyMap"].includes(type.symbol?.name);
    const errorBuiltinReceiver = (node, write) => {
      if (!ts.isCallExpression(node)) return false;
      const type = checker.getTypeAtLocation(write);
      return !checker.isArrayType(type) && !errorCollection(type);
    };
    const errorUndefined = node => ts.isIdentifier(node) && node.text === "undefined" && !errorSymbol(node)?.valueDeclaration;
    const errorNull = node => {
      node = unwrapError(node);
      return node.kind === ts.SyntaxKind.NullKeyword || errorUndefined(node);
    };
    const errorScanTypeOf = node => checker.getTypeAtLocation(unwrapError(node));
    const errorCoerces = node => {
      if (ts.isTemplateSpan(node)) return [node.expression];
      if (ts.isPrefixUnaryExpression(node)
        && (node.operator === ts.SyntaxKind.PlusToken || node.operator === ts.SyntaxKind.MinusToken
          || node.operator === ts.SyntaxKind.TildeToken)) return [node.operand];
      if (!ts.isBinaryExpression(node)) return [];
      if ((node.operatorToken.kind === ts.SyntaxKind.EqualsEqualsToken
          || node.operatorToken.kind === ts.SyntaxKind.ExclamationEqualsToken)
        && (errorNull(node.left) || errorNull(node.right))) return [];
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
    };
    const errorDataLiteral = node => {
      if (ts.isObjectLiteralExpression(node)) return node.properties.every(member =>
        ts.isPropertyAssignment(member) || ts.isShorthandPropertyAssignment(member));
      if (ts.isArrayLiteralExpression(node)) return node.elements.every(element =>
        !ts.isSpreadElement(element) || errorDataLiteral(element.expression));
      return false;
    };
    const errorPureCall = node => {
      const primitive = type => primitiveType(type);
      if (!node.arguments.every(arg => primitive(errorScanTypeOf(arg)))) return false;
      const callee = unwrapError(node.expression);
      if (ts.isIdentifier(callee)) return ["String", "Number", "Boolean", "BigInt", "Symbol"].includes(callee.text) && inLibrary(callee);
      if (!ts.isPropertyAccessExpression(callee)) return false;
      const receiver = unwrapError(callee.expression);
      if (ts.isIdentifier(receiver) && inLibrary(receiver)
        && (receiver.text === "Math" || (receiver.text === "JSON" && callee.name.text === "stringify"))) return true;
      return primitive(errorScanTypeOf(receiver));
    };
    const scanThrownErrorArg = (node, seen = new Set()) => {
      if (ts.isComputedPropertyName(node) && !primitiveType(errorScanTypeOf(node.expression))) {
        return { kind: "non-primitive value", node: node.expression };
      }
      if (ts.isClassExpression(node) || ts.isTaggedTemplateExpression(node)
        || (ts.isBinaryExpression(node) && [ts.SyntaxKind.InKeyword, ts.SyntaxKind.InstanceOfKeyword].includes(node.operatorToken.kind))) {
        return { kind: "call", node };
      }
      const write = errorWriteTarget(node);
      if (write && !errorBuiltinReceiver(node, write)) return { kind: "write", node };
      if (ts.isCallExpression(node) && !errorPureCall(node)) return { kind: "call", node };
      if (ts.isNewExpression(node)) {
        if (!inertErrorConstructor(node, seen)) return { kind: "call", node };
        const aggregate = errorBuiltin(unwrapError(node.expression)) && unwrapError(node.expression).text === "AggregateError";
        if ((node.arguments ?? []).some((arg, index) => {
          let inner = arg;
          while (ts.isParenthesizedExpression(inner) || ts.isSatisfiesExpression(inner) || ts.isAsExpression(inner)) inner = inner.expression;
          return !primitiveType(errorScanTypeOf(arg)) && !errorDataLiteral(inner)
            && !(index === 0 && aggregate && !ts.isArrayLiteralExpression(inner)
              && checker.isArrayType(errorScanTypeOf(arg)));
        })) return { kind: "non-primitive value", node };
      }
      if (errorCoerces(node).some(operand => !primitiveType(errorScanTypeOf(operand)))) return { kind: "non-primitive value", node };
      let bad = null;
      ts.forEachChild(node, child => bad ??= scanThrownErrorArg(child, seen));
      return bad;
    };
    // `x?.trim().toLowerCase()`: everything after `?.` runs only when `x` is present.
    const optionalChain = e => {
      const links = [];
      for (let at = e; ts.isCallExpression(at) && ts.isPropertyAccessExpression(at.expression); at = at.expression.expression) {
        links.unshift(at);
        if (at.expression.questionDotToken) break;
      }
      const first = links[0]?.expression;
      if (!first?.questionDotToken) return undefined;
      const base = E(first.expression);
      const body = links.reduce((value, link) => {
        // `xs?.includes(v)` is the array method, not the string one.
        const receiver = checker.getNonNullableType(checker.getTypeAtLocation(link.expression.expression));
        const prim = (checker.isArrayType(receiver) ? ARRAY_METHODS : STRING_METHODS)[`${link.expression.name.text}/${link.arguments.length}`];
        if (!prim) throw new Error(`method ${link.getText()}`);
        if (prim === "flat" && !checker.isArrayType(checker.getTypeArguments(receiver)[0])) throw new Error("`flat` of items that aren't arrays");
        return `.prim .${prim} [${primArgs(prim, [value, ...link.arguments.map(E)]).join(", ")}]`;
      }, `(${base})`);
      return `.cond (.isNullish (${base})) (.lit .undef) (${body})`;
    };
    const builtinCall = e => {
      const callee = e.expression, args = e.arguments;
      const named = ts.isIdentifier(callee) && inLibrary(callee) ? callee.text
        : ts.isPropertyAccessExpression(callee) && !callee.questionDotToken && ts.isIdentifier(callee.expression) && callee.expression.text === "Number" && inLibrary(callee.expression)
          ? callee.name.text : undefined;
      if (named && NUMBER_TESTS[named] && args.length === 1) return `.prim .${NUMBER_TESTS[named]} [${E(args[0])}]`;
      if (named === "parseInt" && args.length === 1) return `.prim (.parseInt true) [${E(args[0])}]`;
      if (named === "parseInt" && args.length === 2) return `.prim (.parseInt false) [${E(args[0])}]`;
      if (named === "Boolean" && args.length === 1) return `.not (.not (${E(args[0])}))`;
      if (named === "BigInt" && ts.isIdentifier(callee) && args.length === 1) {
        const t = checker.getTypeAtLocation(args[0]);
        const every = (x, flag) => Boolean(x.flags & flag) || (x.isUnion?.() && x.types.length > 0 && x.types.every(u => every(u, flag)));
        if (every(t, ts.TypeFlags.NumberLike)) return `.prim .bigOf [${E(args[0])}]`;
        if (every(t, ts.TypeFlags.BigIntLike)) return E(args[0]);
        throw new Error("`BigInt` is only bridged from a non-null number or bigint");
      }
      if (named === "Number" && ts.isIdentifier(callee) && args.length === 1) {
        const t = checker.getTypeAtLocation(args[0]);
        if (t.flags & ts.TypeFlags.NumberLike) return E(args[0]);
        if (t.flags & (ts.TypeFlags.StringLike | ts.TypeFlags.BooleanLike)) return `.prim .toNum [${E(args[0])}]`;
      }
      if (ts.isPropertyAccessExpression(callee) && callee.name.text === "keys" && ts.isIdentifier(callee.expression)
        && callee.expression.text === "Object" && inLibrary(callee.expression) && args.length === 1) return `.prim .keys [${E(args[0])}]`;
      if (ts.isPropertyAccessExpression(callee) && callee.name.text === "values" && ts.isIdentifier(callee.expression)
        && callee.expression.text === "Object" && inLibrary(callee.expression) && args.length === 1 && isDict(args[0])) return `.prim .recValues [${E(args[0])}]`;
      if (ts.isPropertyAccessExpression(callee) && callee.name.text === "isArray" && ts.isIdentifier(callee.expression)
        && callee.expression.text === "Array" && inLibrary(callee.expression) && args.length === 1) {
        if (!checker.isArrayType(checker.getNonNullableType(checker.getTypeAtLocation(args[0])))) throw new Error("`Array.isArray` on a value not typed as an array");
        return `.prim .isArray [${E(args[0])}]`;
      }
      if (ts.isPropertyAccessExpression(callee) && !callee.questionDotToken) {
        const t = checker.getTypeAtLocation(callee.expression);
        const number = t.flags & ts.TypeFlags.NumberLike, plain = t.flags & (ts.TypeFlags.NumberLike | ts.TypeFlags.BigIntLike | ts.TypeFlags.BooleanLike);
        if (number && callee.name.text === "toFixed" && args.length === 1) return `.prim .toFixed [${E(callee.expression)}, ${E(args[0])}]`;
        if (number && callee.name.text === "toFixed" && !args.length) return `.prim .toText [${E(callee.expression)}]`;
        if (plain && callee.name.text === "toString" && !args.length) return `.prim .toText [${E(callee.expression)}]`;
      }
      return undefined;
    };
    // A `new TaggedError({ ... })` value as the record the typed failure encoding reads.
    const taggedErrorTag = e => {
      if (!ts.isNewExpression(e)) return undefined;
      const t = checker.getTypeAtLocation(e);
      const prop = t.getProperty?.("_tag");
      if (!prop) return undefined;
      const pt = checker.getTypeOfSymbolAtLocation(prop, e);
      return pt.isStringLiteral?.() ? pt.value : undefined;
    };
    const taggedErrorRecord = e => {
      const tag = taggedErrorTag(e);
      if (!tag) throw new Error("a failure that isn't a `TaggedError` object");
      const fields = [`("_tag", .lit (.str ${UNITS(tag)}))`];
      const arg = e.arguments?.[0];
      if (e.arguments?.length > 1) throw new Error("a `TaggedError` with extra constructor arguments");
      if (arg) {
        if (!ts.isObjectLiteralExpression(arg)) throw new Error("a `TaggedError` whose fields aren't an object literal");
        for (const p of arg.properties) {
          if (ts.isShorthandPropertyAssignment(p)) fields.push(`(${lean(p.name.text)}, .var ${lean(scope.get(checker.getShorthandAssignmentValueSymbol(p)))})`);
          else if (ts.isPropertyAssignment(p) && (ts.isIdentifier(p.name) || ts.isStringLiteral(p.name))) fields.push(`(${lean(p.name.text)}, ${E(p.initializer)})`);
          else throw new Error("a `TaggedError` field shape");
        }
      }
      return `.record [${fields.join(", ")}]`;
    };
    const awaitTemps = new Map();    // await expression -> the variable that holds its result
    const catchVars = new Set();     // symbols of `catch (e)` variables
    let awaitCount = 0;
    const E = e => {
      if (e.__sym) return scope.has(e.__sym) ? `.var ${lean(scope.get(e.__sym))}` : `.field (.var "__env") ${lean(e.__sym.name)}`;
      if (ts.isParenthesizedExpression(e) || ts.isAsExpression(e) || ts.isNonNullExpression(e) || ts.isSatisfiesExpression(e)) return E(e.expression);
      if (ts.isTemplateExpression(e)) {
        const part = x => {
          const t = checker.getTypeAtLocation(x);
          if (t.flags & ts.TypeFlags.String) return E(x);
          if (t.flags & ts.TypeFlags.NumberLike) return `.prim .numStr [${E(x)}]`;
          return `.prim .toText [${E(x)}]`;
        };
        const lit = t => `.lit (.str ${UNITS(t)})`;
        // Left-nested, as in the typed view.
        const items = [lit(e.head.text)];
        for (const span of e.templateSpans) items.push(part(span.expression), lit(span.literal.text));
        return items.reduce((sum, item) => `.bin .add (${sum}) (${item})`);
      }
      if (ts.isNumericLiteral(e)) return `.lit (.num ${num(Number(e.text.replace(/_/g, "")))})`;
      if (ts.isBigIntLiteral(e)) return `.lit (.big ${e.text.replace(/n$/, "").replace(/_/g, "")})`;
      if (e.kind === ts.SyntaxKind.TrueKeyword) return ".lit (.bool true)";
      if (e.kind === ts.SyntaxKind.FalseKeyword) return ".lit (.bool false)";
      if (e.kind === ts.SyntaxKind.NullKeyword) return ".lit .null";
      if (ts.isStringLiteralLike(e)) return `.lit (.str ${UNITS(e.text)})`;
      if (ts.isIdentifier(e)) {
        if (e.text === "undefined") return ".lit .undef";
        const s = resolve(e);
        if (decl.__const?.has(s)) return `.field (.var "__env") ${lean(e.text)}`;
        if (decl.__env?.has(s)) return `.field (.field (.var "__env") "__up") ${lean(e.text)}`;
        if (captured.has(s)) return `.field (.var "__scope") ${lean(e.text)}`;
        if (scope.has(s)) return `.var ${lean(scope.get(s))}`;
        const d = s?.valueDeclaration;
        if (d && ts.isVariableDeclaration(d) && d.initializer) return E(d.initializer); // module constant
        throw new Error(`unknown name ${e.text}`);
      }
      if (ts.isPropertyAccessExpression(e) && ts.isIdentifier(e.expression) && resolve(e.expression)?.flags & ts.SymbolFlags.Enum) {
        // A numeric `enum` member is the constant the compiler gives it, as in the typed view.
        const member = checker.getSymbolAtLocation(e.name)?.valueDeclaration;
        const value = member && ts.isEnumMember(member) ? checker.getConstantValue(member) : undefined;
        if (typeof value !== "number") throw new Error("an `enum` member that isn't a numeric constant");
        return `.lit (.num ${num(value)})`;
      }
      if (ts.isPropertyAccessExpression(e)) {
        const continues = ts.isOptionalChain(e) && !e.questionDotToken;
        if (continues) throw new Error("an optional chain that continues past `?.`");
        if (e.name.text === "size" && !e.questionDotToken && isSet(checker.getTypeAtLocation(e.expression))) return `.length (${E(e.expression)})`;
        if (e.name.text === "length") {
          if (!e.questionDotToken) return `.length (${E(e.expression)})`;
          if (!ts.isIdentifier(e.expression)) throw new Error("`?.length` on an expression");
          return `.cond (.isNullish (${E(e.expression)})) (.lit .undef) (.length (${E(e.expression)}))`;
        }
        if (e.questionDotToken) return `.optField (${E(e.expression)}) ${lean(e.name.text)}`;
        if (isDict(e.expression)) return `.prim .recGet [${E(e.expression)}, .lit (.str ${UNITS(e.name.text)})]`;
        return `.field (${E(e.expression)}) ${lean(e.name.text)}`;
      }
      if (ts.isElementAccessExpression(e) && isDict(e.expression)) return `.prim .recGet [${E(e.expression)}, ${E(e.argumentExpression)}]`;
      if (ts.isElementAccessExpression(e)) return `.index (${E(e.expression)}) (${E(e.argumentExpression)})`;
      if (e.kind === ts.SyntaxKind.ThisKeyword) return `.var "this"`;
      if (ts.isArrowFunction(e)) {
        const name = `${key}_lambda${lambdaCount++}`;
        e.__env = captured; e.__name = name;
        queue.push(e); done.set(name, null);
        const copies = [...(e.__const ?? [])].map(c => `(${lean(c.name)}, ${E(ts.factory.createIdentifier(c.name) && idOf(c))})`);
        return `.closure ${lean(name)} (.record [("__up", .var "__scope")${copies.length ? ", " : ""}${copies.join(", ")}])`;
      }
      if (ts.isNewExpression(e) && taggedErrorTag(e)) return taggedErrorRecord(e);
      if (ts.isNewExpression(e) && isSet(checker.getTypeAtLocation(e))) {
        if (!e.arguments?.length) return ".array []";
        if (e.arguments.length === 1 && checker.isArrayType(checker.getTypeAtLocation(e.arguments[0]))) return `.prim .setOf [${E(e.arguments[0])}]`;
        throw new Error("`new Set` on something other than an array");
      }
      if (ts.isNewExpression(e)) { if (!classDecl(e.expression.getText())) throw new Error("`new` on a class outside this code"); useClass(e.expression.text); }
      if (ts.isNewExpression(e)) return `.call ${lean(`${e.expression.text}.__new`)} [${(e.arguments ?? []).map(E).join(", ")}]`;
      if (ts.isTypeOfExpression(e)) return `.typeOf (${E(e.expression)})`;
      if (ts.isConditionalExpression(e)) return `.cond (${E(e.condition)}) (${E(e.whenTrue)}) (${E(e.whenFalse)})`;
      if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.ExclamationToken) return `.not (${E(e.operand)})`;
      if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.MinusToken && ts.isNumericLiteral(e.operand) && Number(e.operand.text) !== 0) return `.lit (.num ${num(-Number(e.operand.text))})`;
      if (ts.isPrefixUnaryExpression(e) && e.operator === ts.SyntaxKind.MinusToken) return `.neg (${E(e.operand)})`;
      if (ts.isObjectLiteralExpression(e) && e.properties.length === 1 && ts.isSpreadAssignment(e.properties[0]) && isDict(e.properties[0].expression)) {
        return `.prim .recCopy [${E(e.properties[0].expression)}]`;
      }
      if (ts.isObjectLiteralExpression(e)) {
        // A leading `{ ...r, k: v }` spread: on a dict it is a copy plus key sets; on a declared
        // record the view keeps the declared fields (`{ r with k := v }`), so spell them out and
        // read each untouched one back off the base.
        const [first, ...rest] = e.properties;
        const spread = first && ts.isSpreadAssignment(first) ? first : null;
        if (!spread && e.properties.some(ts.isSpreadAssignment)) throw new Error("a spread must come first");
        const own = p => {
          if (ts.isShorthandPropertyAssignment(p)) return [p.name.text, `.var ${lean(scope.get(checker.getShorthandAssignmentValueSymbol(p)))}`];
          if (ts.isPropertyAssignment(p)) return [p.name.text, E(p.initializer)];
          throw new Error("object shape");
        };
        if (spread) {
          const t = checker.getApparentType(checker.getTypeAtLocation(spread.expression));
          if (checker.getIndexInfoOfType(t, ts.IndexKind.String)) {
            return rest.reduce((expr, p) => {
              if (ts.isSpreadAssignment(p)) throw new Error("a second spread is not supported");
              const [name, value] = own(p);
              return `.prim .recPut [${expr}, .lit (.str ${UNITS(name)}), ${value}]`;
            }, `.prim .recCopy [${E(spread.expression)}]`);
          }
          const overridden = new Set(rest.map(p => p.name?.text).filter(Boolean));
          const fields = checker.getPropertiesOfType(t).filter(prop => !overridden.has(prop.name))
            .map(prop => `(${lean(prop.name)}, .field (${E(spread.expression)}) ${lean(prop.name)})`);
          return `.record [${fields.concat(rest.map(p => { const [k, v] = own(p); return `(${lean(k)}, ${v})`; })).join(", ")}]`;
        }
        return `.record [${e.properties.map(p => { const [k, v] = own(p); return `(${lean(k)}, ${v})`; }).join(", ")}]`;
      }
      if (ts.isArrayLiteralExpression(e)) {
        if (!e.elements.some(ts.isSpreadElement)) return `.array [${e.elements.map(E).join(", ")}]`;
        // `[...a, b, ...c]`: a run of plain elements is an array of its own.
        const parts = [];
        let run = [];
        const flush = () => { if (run.length) parts.push(`.array [${run.join(", ")}]`); run = []; };
        for (const el of e.elements) {
          if (ts.isSpreadElement(el)) {
            const spread = checker.getTypeAtLocation(el.expression);
            if (!checker.isArrayType(spread) && !isSet(spread)) throw new Error("a spread of something other than an array");
            flush(); parts.push(E(el.expression));
          } else run.push(E(el));
        }
        flush();
        return parts.length === 1 ? `.prim .concat [${parts[0]}, .array []]` : parts.reduce((a, b) => `.prim .concat [${a}, ${b}]`);
      }
      if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && e.expression.expression.getText() === "Math" && MATH[e.expression.name.text] && e.arguments.length === 1) {
        return `.math ${MATH[e.expression.name.text]} (${E(e.arguments[0])})`;
      }
      if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && e.expression.expression.getText() === "Math" && ["min", "max"].includes(e.expression.name.text)) {
        return `.prim .${e.expression.name.text} [${e.arguments.map(E).join(", ")}]`;
      }
      if (ts.isCallExpression(e)) {
        const built = builtinCall(e);
        if (built) return built;
      }
      if (ts.isCallExpression(e) && ts.isOptionalChain(e)) {
        const chain = optionalChain(e);
        if (chain) return chain;
      }
      if (ts.isCallExpression(e) && e.expression.getText() === "String" && e.arguments.length === 1) return `.prim .numStr [${E(e.arguments[0])}]`;
      if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && !e.expression.questionDotToken && !e.questionDotToken
        && checker.isArrayType(checker.getTypeAtLocation(e.expression.expression))) {
        const m = e.expression.name.text, recv = e.expression.expression;
        if (HOF[m] && e.arguments.length === 1) return `.hof .${HOF[m]} (${E(recv)}) ${lean(callback(e.arguments[0], 1))}`;
        if (m === "flatMap" && e.arguments.length === 1
          && !checker.isArrayType(checker.getSignaturesOfType(checker.getTypeAtLocation(e.arguments[0]), ts.SignatureKind.Call)[0]?.getReturnType())) throw new Error("`flatMap` with a callback that doesn't return an array");
        if (m === "flatMap" && e.arguments.length === 1) return `.prim .flat [.hof .map (${E(recv)}) ${lean(callback(e.arguments[0], 1))}]`;
        if (m === "reduce" && e.arguments.length === 2) return `.reduce (${E(recv)}) (${E(e.arguments[1])}) ${lean(callback(e.arguments[0], 2))}`;
      }
      if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && !e.expression.questionDotToken && !e.questionDotToken) {
        const m = `${e.expression.name.text}/${e.arguments.length}`, recv = e.expression.expression;
        const t = checker.getTypeAtLocation(recv);
        const re = m === "test/1" ? regexOf(checker, recv) : ["split/1", "replace/2", "replaceAll/2"].includes(m) ? regexOf(checker, e.arguments[0]) : undefined;
        if (re && m === "test/1") return `.prim (.reTest ${re.lean} ${re.ic}) [${E(e.arguments[0])}]`;
        if (re && m === "split/1") {
          if (re.groups) throw new Error("`split` on a regular expression with groups");
          return `.prim (.reSplit ${re.lean} ${re.ic}) [${E(recv)}]`;
        }
        if (re) return `.prim (.reReplace ${re.lean} ${re.ic} ${re.global}) [${E(recv)}, ${E(e.arguments[1])}]`;
        const table = t.flags & ts.TypeFlags.StringLike ? STRING_METHODS : checker.isArrayType(t) ? ARRAY_METHODS : null;
        if (table?.[m] === "flat" && !checker.isArrayType(checker.getTypeArguments(t)[0])) throw new Error("`flat` of items that aren't arrays");
        if (table?.[m]) return `.prim .${table[m]} [${primArgs(table[m], [recv, ...e.arguments].map(E)).join(", ")}]`;
        if (m === "has/1" && isSet(t)) return `.prim .setHas [${[recv, ...e.arguments].map(E).join(", ")}]`;
      }
      if (ts.isCallExpression(e) && e.expression.kind === ts.SyntaxKind.SuperKeyword) throw new Error("super call outside a constructor");
      if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression) && e.expression.expression.kind === ts.SyntaxKind.SuperKeyword) {
        return `.call ${lean(`${parentOf(decl)}.${e.expression.name.text}`)} [.var "this", ${e.arguments.map(E).join(", ")}]`.replace(", ]", "]");
      }
      if (ts.isCallExpression(e) && ts.isPropertyAccessExpression(e.expression)) {
        const m = e.expression.name.text, o = e.expression.expression;
        const t = checker.getTypeAtLocation(o);
        if (checker.isArrayType(t) && PRELUDE[m] && !program.getSourceFile(join(root, "src/prelude.ts"))) throw new Error("a callback method on an array");
        if (checker.isArrayType(t) && PRELUDE[m]) {
          const d = preludeSym(m);
          if (!done.has(fnKey(d))) { done.set(fnKey(d), null); queue.push(d); }
          return `.call ${lean(fnKey(d))} [${[o, ...e.arguments].map(E).join(", ")}]`;
        }
        if (t.symbol?.flags & ts.SymbolFlags.Class) return `.callM (${E(o)}) ${lean(m)} [${e.arguments.map(E).join(", ")}]`;
        throw new Error(`method ${e.getText()}`);
      }
      // A remeda `purry`/`purryN` dispatcher call is the worker applied to the
      // dispatcher's own parameters: the model emits the worker under the
      // exported name, so `purryN(w, arguments.length, a…)` is the call `w(a…)`
      // and `purry(w, arguments)` is `w` applied to every parameter.
      // `purryWithLazyN(w, lazy, arguments.length, a…)` is `purryN` plus a
      // `lazy` factory only `pipe` reads, so it is the same call `w(a…)`.
      if (ts.isCallExpression(e) && ts.isIdentifier(e.expression) && /^(purry\d*|purryWithLazy\d)$/.test(e.expression.text)) {
        const d = resolve(e.expression)?.valueDeclaration;
        const file = d?.getSourceFile?.().fileName.split(sep).join("/") ?? "";
        // The same trusted-remeda check the translator makes: only the pinned
        // release's helper file gets dispatch semantics — a look-alike `purry`
        // keeps its ordinary call.
        if (remedaHelperFile(file).trusted) {
          const worker = e.arguments[0];
          if (!ts.isIdentifier(worker)) throw new Error(`purry call ${e.getText()}`);
          const wd = resolve(worker)?.valueDeclaration;
          const wf = wd && ts.isVariableDeclaration(wd) && wd.initializer
            && (ts.isArrowFunction(wd.initializer) || ts.isFunctionExpression(wd.initializer))
            ? (wd.initializer.__top ??= wd.name.text, wd.initializer) : wd;
          if (!wf || !(ts.isFunctionDeclaration(wf) || ts.isArrowFunction(wf) || ts.isFunctionExpression(wf))) throw new Error(`purry call ${e.getText()}`);
          if (!done.has(fnKey(wf))) { done.set(fnKey(wf), null); queue.push(wf); }
          const args = e.expression.text === "purry"
            ? decl.parameters.map(p => `.var ${lean(p.name.text)}`)
            : e.arguments.slice(e.expression.text.startsWith("purryWithLazy") ? 3 : 2).map(E);
          const padded = [...args, ...wf.parameters.slice(args.length).map(() => ".lit .undef")];
          return `.call ${lean(fnKey(wf))} [${padded.join(", ")}]`;
        }
      }
      if (ts.isCallExpression(e) && ts.isIdentifier(e.expression)) {
        let d = resolve(e.expression)?.valueDeclaration;
        if (d && ts.isVariableDeclaration(d) && d.initializer && (ts.isArrowFunction(d.initializer) || ts.isFunctionExpression(d.initializer)) && d.parent.parent.parent === d.getSourceFile()) {
          const f = d.initializer; f.__top = d.name.text; d = f;
        } else if (d && !ts.isFunctionDeclaration(d)) return `.callV (${E(e.expression)}) [${e.arguments.map(E).join(", ")}]`;
        if (!d || !(ts.isFunctionDeclaration(d) || ts.isArrowFunction(d) || ts.isFunctionExpression(d))) throw new Error(`call ${e.getText()}`);
        if (!done.has(fnKey(d))) { done.set(fnKey(d), null); queue.push(d); }
        // Missing arguments are `undefined`.
        const padded = [...e.arguments.map(E), ...d.parameters.slice(e.arguments.length).map(() => ".lit .undef")];
        return `.call ${lean(fnKey(d))} [${padded.join(", ")}]`;
      }
      if (ts.isAwaitExpression(e)) {
        const t = awaitTemps.get(e);
        if (t === undefined) throw new Error("an await where the lowering can't hoist it");
        return `.var ${lean(t)}`;
      }
      if (ts.isBinaryExpression(e) && e.operatorToken.kind === ts.SyntaxKind.InstanceOfKeyword) {
        if (eff && ts.isIdentifier(e.right) && e.right.text === "Error" && ts.isIdentifier(e.left) && catchVars.has(resolve(e.left))) return ".lit (.bool true)";
        throw new Error("`instanceof` other than on a caught error");
      }
      if (ts.isBinaryExpression(e)) {
        const op = e.operatorToken.getText();
        if (op === "===" || op === "!==" ) {
          const isUndef = n => n.getText() === "undefined";
          void isUndef;
        }
        if (["===", "!==", "==", "!="].includes(op)) {
          const [call, other] = e.right.kind === ts.SyntaxKind.NullKeyword ? [e.left, e.right] : [e.right, e.left];
          const re = other.kind === ts.SyntaxKind.NullKeyword && ts.isCallExpression(call) && ts.isPropertyAccessExpression(call.expression)
            && call.expression.name.text === "match" && call.arguments.length === 1 ? regexOf(checker, call.arguments[0]) : undefined;
          if (re) {
            const test = `.prim (.reTest ${re.lean} ${re.ic}) [${E(call.expression.expression)}]`;
            return op.startsWith("!") ? test : `.not (${test})`;
          }
        }
        if (op === "??") return `.coalesce (${E(e.left)}) (${E(e.right)})`;
        if (op === "||") return `.or (${E(e.left)}) (${E(e.right)})`;
        if (op === "&&") return `.and (${E(e.left)}) (${E(e.right)})`;
        if ((op === "==" || op === "===") && e.right.kind === ts.SyntaxKind.NullKeyword && op === "==") return `.isNullish (${E(e.left)})`;
        if (op === "!=" && e.right.kind === ts.SyntaxKind.NullKeyword) return `.not (.isNullish (${E(e.left)}))`;
        if (e.operatorToken.kind === ts.SyntaxKind.InKeyword && isDict(e.right)) return `.prim .recHas [${E(e.right)}, ${E(e.left)}]`;
        if (OPS[op]) return `.bin .${OPS[op]} (${E(e.left)}) (${E(e.right)})`;
      }
      throw new Error(`expression: ${e.getText()}`);
    };
    const S = (s, out) => {
      if (s.__decls) { S({ declarationList: s.__decls, __var: true }, out); return; }
      if (s.__expr) { S({ expression: s.__expr, __stmt: true }, out); return; }
      if (s.__var) {
        for (const d of s.declarationList.declarations) {
          if (!ts.isIdentifier(d.name)) throw new Error("this declaration pattern");
          out.push(`.set ${lean(bind(d.name))} (${d.initializer ? E(d.initializer) : ".lit .undef"})`);
        }
        return;
      }
      if (s.__stmt) {
        const e = s.expression;
        if ((ts.isPostfixUnaryExpression(e) || ts.isPrefixUnaryExpression(e)) && ts.isIdentifier(e.operand) && (e.operator === ts.SyntaxKind.PlusPlusToken || e.operator === ts.SyntaxKind.MinusMinusToken)) {
          const n = lean(scope.get(resolve(e.operand)));
          out.push(`.set ${n} (.bin .${e.operator === ts.SyntaxKind.PlusPlusToken ? "add" : "sub"} (.var ${n}) (.lit (.num (F64.ofInt (1)))))`);
          return;
        }
        if (ts.isBinaryExpression(e)) {
          const { left, right, operatorToken: t } = e, op = t.getText();
          const value = op === "=" ? E(right) : op === "+=" ? `.bin .add (${E(left)}) (${E(right)})` : op === "-=" ? `.bin .sub (${E(left)}) (${E(right)})` : null;
          if (value === null || !ts.isIdentifier(left)) throw new Error("this `for` step");
          out.push(`.set ${lean(scope.get(resolve(left)))} (${value})`);
          return;
        }
        throw new Error("this `for` step");
      }
      if (ts.isBlock(s)) { for (const c of s.statements) S(c, out); return; }
      if (ts.isVariableStatement(s)) {
        for (const d of s.declarationList.declarations) {
          const v = d.initializer ? E(d.initializer) : ".lit .undef";
          if (ts.isObjectBindingPattern(d.name)) {
            const tmp = `__obj${d.pos}`;
            out.push(`.set ${lean(tmp)} (${v})`);
            for (const el of d.name.elements) {
              if (el.dotDotDotToken || el.initializer || !ts.isIdentifier(el.name)) throw new Error("this destructuring");
              out.push(`.set ${lean(bind(el.name))} (.field (.var ${lean(tmp)}) ${lean((el.propertyName ?? el.name).text)})`);
            }
            continue;
          }
          if (!ts.isIdentifier(d.name)) throw new Error("this declaration pattern");
          const sym = checker.getSymbolAtLocation(d.name);
          if (captured.has(sym)) out.push(`.setField (.var "__scope") ${lean(d.name.text)} (${v})`);
          else out.push(`.set ${lean(bind(d.name))} (${v})`);
        }
        return;
      }
      if (ts.isReturnStatement(s)) {
        if (inForEach) { if (s.expression) throw new Error("a value returned from `forEach`"); out.push(".cont"); return; }
        out.push(`.ret (${s.expression ? E(s.expression) : ".lit .undef"})`); return;
      }
      if (ts.isBreakStatement(s)) { if (s.label) throw new Error("a labelled `break`"); out.push(".brk"); return; }
      if (ts.isContinueStatement(s)) { if (s.label) throw new Error("a labelled `continue`"); out.push(".cont"); return; }
      if (ts.isThrowStatement(s)) {
        // Inert errors have no behaviour a return value can see, and a bridge covers no thrown path.
        // Anything whose constructor can run user code is refused here, not approximated.
        if (ts.isNewExpression(s.expression) && inertErrorConstructor(s.expression)) {
          if (errorBuiltin(unwrapError(s.expression.expression))) {
            const bad = scanThrownErrorArg(s.expression);
            if (bad) throw new Error(`a ${bad.kind} inside a thrown error's arguments`);
          }
          out.push(`.throw (.lit (.str ${UNITS("Error")}))`); return;
        }
        if (ts.isNewExpression(s.expression)) throw new Error("only a built-in error class, or an inert error subclass, can be thrown");
        out.push(`.throw (${E(s.expression)})`); return;
      }
      if (ts.isIfStatement(s)) {
        const c = E(s.expression), t = [], f = [];
        S(s.thenStatement, t); if (s.elseStatement) S(s.elseStatement, f);
        out.push(`.ite (${c}) [${t.join(", ")}] [${f.join(", ")}]`); return;
      }
      if (ts.isSwitchStatement(s)) {
        const tmp = `__sw${s.pos}`;
        out.push(`.set ${lean(tmp)} (${E(s.expression)})`);
        const clauses = [...s.caseBlock.clauses];
        const caseBody = c => (c.statements.length === 1 && ts.isBlock(c.statements[0]) ? [...c.statements[0].statements] : [...c.statements]);
        // Empty clauses fall through into the next one; anything else must end its own case.
        const chain = i => {
          if (i >= clauses.length) return "";
          let j = i, tests = [];
          while (true) {
            const c = clauses[j];
            if (ts.isDefaultClause(c)) throw new Error("`default` that shares a case");
            tests.push(`.bin .eq (.var ${lean(tmp)}) (${E(c.expression)})`);
            if (c.statements.length) break;
            j += 1;
            if (j >= clauses.length) throw new Error("an empty last case");
            if (ts.isDefaultClause(clauses[j]) && !clauses[j].statements.length) throw new Error("an empty `default`");
            if (ts.isDefaultClause(clauses[j])) break;
          }
          const body = [], stmts = caseBody(clauses[j]);
          if (stmts.at(-1) && ts.isBreakStatement(stmts.at(-1))) stmts.pop();
          else if (j + 1 < clauses.length && !(stmts.at(-1) && (ts.isReturnStatement(stmts.at(-1)) || ts.isThrowStatement(stmts.at(-1))))) throw new Error("a `case` that falls through");
          for (const c of stmts) S(c, body);
          const test = tests.reduceRight((rest, t) => rest === null ? t : `.or (${t}) (${rest})`, null);
          const next = clauses[j + 1];
          if (next && ts.isDefaultClause(next)) {
            const fin = []; const ds = caseBody(next);
            if (ds.at(-1) && ts.isBreakStatement(ds.at(-1))) ds.pop();
            for (const c of ds) S(c, fin);
            if (j + 2 < clauses.length) throw new Error("`default` before the last case");
            return `.ite (${test}) [${body.join(", ")}] [${fin.join(", ")}]`;
          }
          const rest = chain(j + 1);
          return `.ite (${test}) [${body.join(", ")}] [${rest}]`;
        };
        if (ts.isDefaultClause(clauses[0])) throw new Error("`default` first");
        out.push(chain(0));
        return;
      }
      if (ts.isEmptyStatement?.(s)) return;
      if (ts.isDoStatement(s)) throw new Error("`do` loops");
      if (ts.isForStatement(s) || ts.isWhileStatement(s)) {
        if (ts.isForStatement(s) && s.initializer) {
          if (!ts.isVariableDeclarationList(s.initializer)) throw new Error("this `for` initializer");
          S(ts.factory.createVariableStatement ? { __decls: s.initializer } : s, out);
        }
        const idx = loops.length; loops.push(null);
        const loop = `${key}_loop${idx}`;
        const test = ts.isWhileStatement(s) ? s.expression : s.condition;
        if (!test) throw new Error("a `for` with no condition");
        const c = E(test), body = [], step = [];
        S(s.statement, body);
        if (ts.isForStatement(s) && s.incrementor) S({ __expr: s.incrementor }, step);
        loops[idx] = `def ${loop} : List Stmt := [${body.join(", ")}]\n\ndef ${loop}_step : List Stmt := [${step.join(", ")}]`;
        loopMeta.push({ key, idx, name: loop, kind: "while", item: null, text: body.join(" ") + step.join(" ") });
        out.push(`.whileL (${c}) ${loop} ${loop}_step`); return;
      }
      if (ts.isTryStatement(s)) throw new Error("try");
      if (ts.isForOfStatement(s)) {
        const x = bind(s.initializer.declarations[0].name), arr = E(s.expression), body = [];
        const idx = loops.length; loops.push(null);
        S(s.statement, body);
        const loop = `${key}_loop${idx}`;
        const assigned = [...new Set(body.join(" ").match(/\.set "[^"]+"/g)?.map(m => m.slice(6, -1)) ?? [])];
        info[key] = { loop, item: x, carried: assigned.filter(v => taken.has(v) && v !== x) };
        loops[idx] = `def ${loop} : List Stmt := [${body.join(", ")}]`;
        loopMeta.push({ key, idx, name: loop, kind: "for", item: x, text: body.join(" ") });
        out.push(`.forOf ${lean(x)} (${arr}) ${loop}`); return;
      }
      if (ts.isExpressionStatement(s) && ts.isCallExpression(s.expression) && ts.isPropertyAccessExpression(s.expression.expression) && s.expression.expression.name.text === "pop") {
        out.push(`.pop (${E(s.expression.expression.expression)})`); return;
      }
      if (ts.isExpressionStatement(s) && ts.isCallExpression(s.expression) && s.expression.expression.getText() === "__stuck") {
        out.push(`.expr (.call "__stuck" [])`); return;
      }
      if (ts.isExpressionStatement(s) && ts.isAwaitExpression(s.expression)) { out.push(".await"); return; }
      if (ts.isExpressionStatement(s) && ts.isCallExpression(s.expression) && ts.isPropertyAccessExpression(s.expression.expression) && s.expression.expression.name.text === "forEach"
        && s.expression.arguments.length === 1 && isFnExpr(s.expression.arguments[0]) && checker.isArrayType(checker.getTypeAtLocation(s.expression.expression.expression))) {
        const fn = s.expression.arguments[0];
        if (fn.parameters.length !== 1 || !ts.isIdentifier(fn.parameters[0].name)) throw new Error("a `forEach` with this parameter shape");
        const x = bind(fn.parameters[0].name), arr = E(s.expression.expression.expression), body = [];
        const idx = loops.length; loops.push(null);
        const was = inForEach; inForEach = true;
        if (ts.isBlock(fn.body)) S(fn.body, body); else S({ expression: fn.body, __plain: true, kind: ts.SyntaxKind.ExpressionStatement }, body);
        inForEach = was;
        const loop = `${key}_loop${idx}`;
        loops[idx] = `def ${loop} : List Stmt := [${body.join(", ")}]`;
        loopMeta.push({ key, idx, name: loop, kind: "for", item: x, text: body.join(" ") });
        out.push(`.forOf ${lean(x)} (${arr}) ${loop}`); return;
      }
      if (ts.isExpressionStatement(s) && ts.isCallExpression(s.expression) && ts.isPropertyAccessExpression(s.expression.expression) && s.expression.expression.name.text === "push") {
        const r = s.expression.expression.expression;
        if (ts.isIdentifier(r) && scope.has(resolve(r)) && ownedArray(resolve(r))) {
          const n = lean(scope.get(resolve(r))), args = s.expression.arguments;
          // All the arguments are evaluated before any of them is added.
          if (args.length === 1) out.push(`.set ${n} (.prim .append [.var ${n}, ${E(args[0])}])`);
          else out.push(`.set ${n} (.prim .concat [.var ${n}, .array [${args.map(E).join(", ")}]])`);
          return;
        }
        if (s.expression.arguments.length !== 1) throw new Error("`push` with several arguments on an array something else may hold");
        out.push(`.push (${E(s.expression.expression.expression)}) (${E(s.expression.arguments[0])})`); return;
      }
      if (ts.isExpressionStatement(s) && ts.isCallExpression(s.expression) && ts.isPropertyAccessExpression(s.expression.expression) && s.expression.expression.name.text === "add"
        && s.expression.arguments.length === 1 && isSet(checker.getTypeAtLocation(s.expression.expression.expression))) {
        const r = s.expression.expression.expression;
        if (!ts.isIdentifier(r) || !scope.has(resolve(r)) || !ownedArray(resolve(r))) throw new Error("`add` on a set something else may hold");
        const n = lean(scope.get(resolve(r)));
        out.push(`.set ${n} (.prim .setAdd [.var ${n}, ${E(s.expression.arguments[0])}])`); return;
      }
      if (ts.isExpressionStatement(s) && ts.isCallExpression(s.expression) && s.expression.expression.kind === ts.SyntaxKind.SuperKeyword) {
        out.push(`.expr (.call ${lean(`${parentOf(decl)}.__init`)} [.var "this", ${s.expression.arguments.map(E).join(", ")}])`.replace(", ])", "])")); return;
      }
      if (ts.isExpressionStatement(s) && (ts.isPostfixUnaryExpression(s.expression) || ts.isPrefixUnaryExpression(s.expression))) { S({ __expr: s.expression }, out); return; }
      if (ts.isExpressionStatement(s) && ts.isBinaryExpression(s.expression)) {
        const { left, right, operatorToken: t } = s.expression;
        const op = t.getText();
        const value = op === "=" ? E(right) : op === "+=" ? `.bin .add (${E(left)}) (${E(right)})` : op === "-=" ? `.bin .sub (${E(left)}) (${E(right)})` : null;
        if (value === null) throw new Error(`assignment ${op}`);
        const target = ts.isIdentifier(left) ? resolve(left) : null;
        if (target && decl.__env?.has(target)) out.push(`.setField (.field (.var "__env") "__up") ${lean(left.text)} (${value})`);
        else if (target && captured.has(target)) out.push(`.setField (.var "__scope") ${lean(left.text)} (${value})`);
        else if (ts.isIdentifier(left)) out.push(`.set ${lean(scope.get(resolve(left)))} (${value})`);
        else if ((ts.isPropertyAccessExpression(left) || ts.isElementAccessExpression(left)) && isDict(left.expression)) {
          const key = ts.isElementAccessExpression(left) ? E(left.argumentExpression) : `.lit (.str ${UNITS(left.name.text)})`;
          const r = ts.isIdentifier(left.expression) ? resolve(left.expression) : null;
          if (r && scope.has(r) && !captured.has(r) && !decl.__env?.has(r) && ownedRecord(r)) {
            const n = lean(scope.get(r));
            out.push(`.set ${n} (.prim .recPut [.var ${n}, ${key}, ${value}])`);
          } else out.push(`.expr (.prim .recSet [${E(left.expression)}, ${key}, ${value}])`);
        }
        else if (ts.isPropertyAccessExpression(left)) out.push(`.setField (${E(left.expression)}) ${lean(left.name.text)} (${value})`);
        else if (ts.isElementAccessExpression(left)) out.push(`.setIndex (${E(left.expression)}) (${E(left.argumentExpression)}) (${value})`);
        else throw new Error("assignment target");
        return;
      }
      if (ts.isExpressionStatement(s)) { out.push(`.expr (${E(s.expression)})`); return; }
      throw new Error(`statement: ${s.getText()}`);
    };
    // --- async: statements that wait or reject. Everything else goes through S, as plain Core.
    const AS = (s, out) => {
      const unwrapP = n => { while (ts.isParenthesizedExpression(n) || ts.isAsExpression(n) || ts.isNonNullExpression(n)) n = n.expression; return n; };
      const hasAsync = n => { let found = false; walk(n, m => { if (ts.isAwaitExpression(m) || ts.isThrowStatement(m) || ts.isTryStatement(m)) found = true; }); return found; };
      const sync = n => { const part = []; S(n, part); for (const c of part) out.push(`.stmt (${c})`); };
      // The awaits of an expression, innermost and leftmost first. One that isn't certain to run
      // (right of `&&`, a branch of `?:`, a callback) can't be moved before the rest.
      const hoist = (root, into) => {
        const found = [];
        const visit = (n, certain) => {
          if (ts.isFunctionLike(n)) { if (hasAsync(n)) throw new Error("an await inside a callback"); return; }
          if (ts.isConditionalExpression(n)) { visit(n.condition, certain); visit(n.whenTrue, false); visit(n.whenFalse, false); return; }
          if (ts.isBinaryExpression(n) && [ts.SyntaxKind.AmpersandAmpersandToken, ts.SyntaxKind.BarBarToken, ts.SyntaxKind.QuestionQuestionToken].includes(n.operatorToken.kind)) {
            visit(n.left, certain); visit(n.right, false); return;
          }
          if (ts.isOptionalChain(n)) { ts.forEachChild(n, c => visit(c, false)); return; }
          ts.forEachChild(n, c => visit(c, certain));
          if (ts.isAwaitExpression(n)) {
            if (!certain) throw new Error("an await that is not certain to run");
            found.push(n);
          }
        };
        visit(root, true);
        for (const a of found) {
          const t = `__aw${awaitCount++}`;
          awaitTemps.set(a, t);
          into.push(awaitCall(a, t));
        }
      };
      const awaitCall = (a, target) => {
        const call = unwrapP(a.expression);
        if (!ts.isCallExpression(call) || !ts.isIdentifier(unwrapP(call.expression))) throw new Error("an await on something other than a call of a named function");
        const callee = unwrapP(call.expression);
        let symbol = checker.getSymbolAtLocation(callee);
        const module = symbol?.declarations?.find(ts.isImportSpecifier)?.parent.parent.parent.moduleSpecifier.text;
        if (symbol && symbol.flags & ts.SymbolFlags.Alias) symbol = checker.getAliasedSymbol(symbol);
        const d = symbol?.valueDeclaration;
        if (!d) throw new Error(`await of ${callee.text}`);
        const name = ts.isFunctionDeclaration(d) ? d.name.text : ts.isVariableDeclaration(d) && ts.isIdentifier(d.name) ? d.name.text : undefined;
        const file = relative(root, realpathSync(d.getSourceFile().fileName)).split(sep).join("/");
        const entry = effectByKey.get(`${file}::${name}`) ?? (module && !module.startsWith(".") ? effectByKey.get(`${module}::${name}`) : undefined);
        const args = call.arguments.map(E);
        if (entry) return `.await ${lean(target)} ${lean(entry.id)} [${args.join(", ")}]`;
        const fnDecl = ts.isFunctionDeclaration(d) ? d : (ts.isVariableDeclaration(d) && d.initializer && (ts.isArrowFunction(d.initializer) || ts.isFunctionExpression(d.initializer)) ? (d.initializer.__top = d.name.text, d.initializer) : null);
        if (!fnDecl || !isAsyncDecl(fnDecl)) throw new Error(`await of ${callee.text}, which is neither an effect nor an async function of the package`);
        if (!done.has(fnKey(fnDecl))) { done.set(fnKey(fnDecl), null); queue.push(fnDecl); }
        const padded = [...args, ...fnDecl.parameters.slice(args.length).map(() => ".lit .undef")];
        return `.awaitFn ${lean(target)} ${lean(fnKey(fnDecl))} [${padded.join(", ")}]`;
      };
      const list = n => { const inner = []; AS(n, inner); return `[${inner.join(", ")}]`; };

      if (ts.isBlock(s)) { for (const c of s.statements) AS(c, out); return; }
      // A branch or a return is kept at this level, so a bridge walks it the same way with or without awaits.
      if (!hasAsync(s) && ts.isReturnStatement(s) && !inForEach) { out.push(`.ret (${s.expression ? E(s.expression) : ".lit .undef"})`); return; }
      if (!hasAsync(s) && ts.isIfStatement(s)) {
        out.push(`.ite (${E(s.expression)}) ${list(s.thenStatement)} ${s.elseStatement ? list(s.elseStatement) : "[]"}`);
        return;
      }
      if (!hasAsync(s)) { sync(s); return; }
      if (ts.isThrowStatement(s)) {
        const e = unwrapP(s.expression);
        if (ts.isIdentifier(e) && catchVars.has(resolve(e))) { out.push(`.throw (${E(e)})`); return; }
        if (!ts.isNewExpression(e) || !/^(Range|Type|Syntax|Reference|URI|Eval)?Error$/.test(e.expression.getText())) throw new Error("a throw other than of an Error");
        hoist(e, out);
        const message = e.arguments?.length ? E(e.arguments[0]) : `.lit (.str [])`;
        out.push(`.throw (.record [("name", .lit (.str ${UNITS(e.expression.getText())})), ("message", ${message})])`);
        return;
      }
      if (ts.isExpressionStatement(s) && ts.isAwaitExpression(unwrapP(s.expression))) { out.push(awaitCall(unwrapP(s.expression), "")); return; }
      if (ts.isIfStatement(s)) {
        hoist(s.expression, out);
        out.push(`.ite (${E(s.expression)}) ${list(s.thenStatement)} ${s.elseStatement ? list(s.elseStatement) : "[]"}`);
        return;
      }
      if (ts.isTryStatement(s)) {
        const body = list(s.tryBlock);
        let node = null;
        if (s.catchClause) {
          const v = s.catchClause.variableDeclaration;
          let x = "__unused";
          if (v) { x = bind(v.name); catchVars.add(checker.getSymbolAtLocation(v.name)); }
          node = `.tryCatch ${body} ${lean(x)} ${list(s.catchClause.block)}`;
        }
        if (s.finallyBlock) out.push(`.tryFinally ${node === null ? body : `[${node}]`} ${list(s.finallyBlock)}`);
        else out.push(node);
        return;
      }
      if (ts.isForOfStatement(s)) {
        const x = bind(s.initializer.declarations[0].name);
        hoist(s.expression, out);
        out.push(`.forOf ${lean(x)} (${E(s.expression)}) ${list(s.statement)}`);
        return;
      }
      if (ts.isWhileStatement(s) || ts.isForStatement(s)) {
        if (ts.isForStatement(s) && s.initializer) {
          if (!ts.isVariableDeclarationList(s.initializer)) throw new Error("this `for` initializer");
          if (hasAsync(s.initializer)) throw new Error("an await in a `for` initializer");
          const init = [];
          S({ __decls: s.initializer }, init);
          for (const c of init) out.push(`.stmt (${c})`);
        }
        const test = ts.isWhileStatement(s) ? s.expression : s.condition;
        if (!test) throw new Error("a `for` with no condition");
        const step = [];
        if (ts.isForStatement(s) && s.incrementor) { const part = []; S({ __expr: s.incrementor }, part); for (const c of part) step.push(`.stmt (${c})`); }
        if (hasAsync(test)) {
          // The test runs every turn, so its awaits move into the loop: while (true) { awaits; if (!test) break; body }
          const head = [];
          hoist(test, head);
          head.push(`.ite (.not (${E(test)})) [.brk] []`);
          out.push(`.whileL (.lit (.bool true)) [${head.join(", ")}, ${list(s.statement).slice(1, -1)}] [${step.join(", ")}]`);
        } else {
          out.push(`.whileL (${E(test)}) ${list(s.statement)} [${step.join(", ")}]`);
        }
        return;
      }
      if (ts.isReturnStatement(s)) {
        hoist(s, out);
        out.push(`.ret (${s.expression ? E(s.expression) : ".lit .undef"})`);
        return;
      }
      if (ts.isVariableStatement(s) || ts.isExpressionStatement(s)) {
        hoist(s, out);
        sync(s);
        return;
      }
      throw new Error(`async statement: ${s.getText().slice(0, 40)}`);
    };
    // --- Effect chains: compile the cold `Effect` value into the statements of its one run.
    // An alias (`const e = …`) is remembered as syntax, not as a value: constructing an Effect
    // does nothing, and the supported functions here return the effect rather than yielding it.
    const effectAliases = new Map();
    let effTempCount = 0;
    const effTmp = () => {
      let n = `__eff${effTempCount++}`, i = 1;
      while (taken.has(n)) n = `__eff${effTempCount++}_${i++}`;
      taken.add(n);
      return n;
    };
    const alist = xs => `[${xs.join(", ")}]`;
    const unwrapEff = n => { while (ts.isParenthesizedExpression(n) || ts.isAsExpression(n) || ts.isNonNullExpression(n) || ts.isSatisfiesExpression(n)) n = n.expression; return n; };
    const isEffectValue = n => Boolean(effectTypeOf(checker.getTypeAtLocation(n)));
    const bindOnce = id => {
      const sym = checker.getSymbolAtLocation(id);
      if (scope.has(sym)) return scope.get(sym);
      return bind(id);
    };
    const pipeFunction = callee => {
      if (!ts.isIdentifier(callee)) return false;
      const site = checker.getSymbolAtLocation(callee)?.declarations?.[0];
      if (!ts.isImportSpecifier(site)) return false;
      if ((site.propertyName ?? site.name).text !== "pipe") return false;
      return isEffectPackage(site.parent.parent.parent.moduleSpecifier.text);
    };
    const effectBody = fn => {
      if (!ts.isArrowFunction(fn) && !ts.isFunctionExpression(fn)) throw new Error("an Effect callback that isn't written in place");
      if (!ts.isBlock(fn.body)) return fn.body;
      if (fn.body.statements.length === 1 && ts.isReturnStatement(fn.body.statements[0]) && fn.body.statements[0].expression) return fn.body.statements[0].expression;
      throw new Error("an Effect callback whose body isn't a single return");
    };
    const callbackParam = fn => {
      if (fn.parameters.length !== 1 || !ts.isIdentifier(fn.parameters[0].name) || fn.parameters[0].initializer) throw new Error("an Effect callback with this parameter shape");
      return bindOnce(fn.parameters[0].name);
    };
    const compileEffect = node => {
      node = unwrapEff(node);
      if (ts.isIdentifier(node)) {
        const sym = resolve(node);
        if (effectAliases.has(sym)) return compileEffect(effectAliases.get(sym));
        throw new Error(`an Effect value that isn't a pipe chain or constructor: ${node.getText()}`);
      }
      if (ts.isConditionalExpression(node)) {
        const yes = compileEffect(node.whenTrue), no = compileEffect(node.whenFalse);
        return out => [`.ite (${E(node.condition)}) ${alist(yes(out))} ${alist(no(out))}`];
      }
      if (!ts.isCallExpression(node)) throw new Error(`an Effect expression: ${node.getText()}`);
      const callee = unwrapEff(node.expression);
      const member = effectMember(ts, checker, callee);
      if (member === "succeed" && node.arguments.length === 1) {
        const value = node.arguments[0];
        return out => [`.stmt (.set ${lean(out)} (${E(value)}))`];
      }
      if ((member === "fail" || member === "failTagged") && node.arguments.length === 1) {
        const error = node.arguments[0];
        return out => [`.effFail (${E(error)})`];
      }
      const combinators = new Set(["map", "flatMap", "catchTag"]);
      if (member && combinators.has(member) && node.arguments.length && isEffectValue(unwrapEff(node.arguments[0]))) {
        return applyStage(compileEffect(node.arguments[0]), member, [...node.arguments].slice(1), node);
      }
      if (ts.isPropertyAccessExpression(callee) && callee.name.text === "pipe" && isEffectValue(callee.expression)) {
        return compilePipe(callee.expression, [...node.arguments], node);
      }
      if (pipeFunction(callee) && node.arguments.length >= 1) {
        return compilePipe(node.arguments[0], [...node.arguments].slice(1), node);
      }
      throw new Error(`an Effect expression: ${node.getText()}`);
    };
    const compilePipe = (first, stages, at) => {
      if (!isEffectValue(first)) throw new Error("`pipe` here applies to an Effect");
      let acc = compileEffect(first);
      for (const stage of stages) {
        const snode = unwrapEff(stage);
        if (!ts.isCallExpression(snode)) throw new Error(`an Effect pipe stage: ${stage.getText()}`);
        const member = effectMember(ts, checker, unwrapEff(snode.expression));
        if (!member) throw new Error(`an Effect pipe stage: ${stage.getText()}`);
        acc = applyStage(acc, member, [...snode.arguments], snode);
      }
      return acc;
    };
    const syncCallback = (fn, input, out) => {
      const param = callbackParam(fn);
      const lines = [`.stmt (.set ${lean(param)} (.var ${lean(input)}))`];
      if (!ts.isBlock(fn.body)) {
        lines.push(`.stmt (.set ${lean(out)} (${E(fn.body)}))`);
        return lines;
      }
      const statements = [...fn.body.statements];
      const last = statements.pop();
      if (!last || !ts.isReturnStatement(last) || !last.expression) throw new Error("a `map` callback whose body doesn't end in a return");
      for (const st of statements) {
        if (!ts.isVariableStatement(st) && !ts.isExpressionStatement(st)) throw new Error("a `map` callback with this statement shape");
        const part = [];
        S(st, part);
        for (const c of part) lines.push(`.stmt (${c})`);
      }
      lines.push(`.stmt (.set ${lean(out)} (${E(last.expression)}))`);
      return lines;
    };
    function applyStage(input, member, args, at) {
      if (member === "map" && args.length === 1) {
        const fn = unwrapEff(args[0]);
        return out => {
          const x = effTmp();
          return [...input(x), ...syncCallback(fn, x, out)];
        };
      }
      if (member === "flatMap" && args.length === 1) {
        const fn = unwrapEff(args[0]);
        const body = effectBody(fn);
        return out => {
          const x = effTmp();
          const param = callbackParam(fn);
          return [...input(x), `.stmt (.set ${lean(param)} (.var ${lean(x)}))`, ...compileEffect(body)(out)];
        };
      }
      if (member === "catchTag" && args.length === 2 && ts.isStringLiteralLike(unwrapEff(args[0]))) {
        const tag = unwrapEff(args[0]).text;
        const fn = unwrapEff(args[1]);
        const body = effectBody(fn);
        const param = callbackParam(fn);
        return out => [`.catchTag ${UNITS(tag)} ${alist(input(out))} ${lean(param)} ${alist(compileEffect(body)(out))}`];
      }
      throw new Error(`an unsupported Effect combinator in a bridge: ${at.getText()}`);
    }
    const ES = (s, out) => {
      if (ts.isBlock(s)) { for (const c of s.statements) ES(c, out); return; }
      if (ts.isVariableStatement(s)) {
        const decls = [...s.declarationList.declarations];
        const effects = decls.map(d => d.initializer && isEffectValue(d.initializer));
        if (effects.some(Boolean)) {
          if (!effects.every(Boolean) || decls.length !== 1) throw new Error("an Effect binding mixed with plain declarations");
          const d = decls[0];
          if (!ts.isIdentifier(d.name)) throw new Error("this Effect declaration pattern");
          if (!(d.parent.flags & ts.NodeFlags.Const)) throw new Error("a mutable binding of an Effect");
          effectAliases.set(checker.getSymbolAtLocation(d.name), unwrapEff(d.initializer));
          return;
        }
        const part = [];
        S(s, part);
        for (const c of part) out.push(`.stmt (${c})`);
        return;
      }
      if (ts.isReturnStatement(s)) {
        if (!s.expression) throw new Error("an Effect function must return an Effect");
        const result = effTmp();
        out.push(...compileEffect(s.expression)(result), `.ret (.var ${lean(result)})`);
        return;
      }
      if (ts.isIfStatement(s)) {
        const yes = [], no = [];
        ES(s.thenStatement, yes);
        if (s.elseStatement) ES(s.elseStatement, no);
        out.push(`.ite (${E(s.expression)}) ${alist(yes)} ${alist(no)}`);
        return;
      }
      if (ts.isExpressionStatement(s) && !isEffectValue(s.expression)) {
        const part = [];
        S(s, part);
        for (const c of part) out.push(`.stmt (${c})`);
        return;
      }
      throw new Error(`Effect statement: ${s.getText().slice(0, 60)}`);
    };
    if (decl.__env) params.unshift("__env");
    if (decl.__this) params.unshift("this");
    const body = [...prelude];
    for (const [n, init] of defaults) body.push(`.ite (.bin .eq (.var ${lean(n)}) (.lit .undef)) [.set ${lean(n)} (${E(init)})] []`);
    if (hasLambda) body.push(`.set "__scope" (.record [${[...decl.parameters].filter(p => captured.has(checker.getSymbolAtLocation(p.name))).map(p => `(${lean(p.name.text)}, .var ${lean(p.name.text)})`).join(", ")}])`);
    if (asyncMode) {
      const abody = [];
      for (const c of body) abody.push(`.stmt (${c})`);
      if (effectMode) ES(ts.isBlock(decl.body) ? decl.body : ts.factory.createReturnStatement(decl.body), abody);
      else AS(ts.isBlock(decl.body) ? decl.body : ts.factory.createReturnStatement(decl.body), abody);
      done.set(key, `${[...loops].reverse().map(l => `${l}\n\n`).join("")}def ${key} : AFn := { params := [${params.map(lean).join(", ")}], body := [\n    ${abody.join(",\n    ")}] }`);
      return;
    }
    if (ts.isBlock(decl.body)) S(decl.body, body); else body.push(`.ret (${E(decl.body)})`);
    if (body.includes(".await") || decl.modifiers?.some(m => m.kind === ts.SyntaxKind.AsyncKeyword)) {
      const segs = [[]];
      for (const b of body) { if (b === ".await") segs.push([]); else segs.at(-1).push(b); }
      done.set(key, `def ${key}_segs : List (List Stmt) := [${segs.map(g => `[${g.join(", ")}]`).join(",\n  ")}]\n\ndef ${key} : Fn := { params := [${params.map(lean).join(", ")}], body := [] }`);
      return;
    }
    done.set(key, `${[...loops].reverse().map(l => `${l}\n\n`).join("")}def ${key} : Fn := { params := [${params.map(lean).join(", ")}], body := [\n    ${body.join(",\n    ")}] }`);
  }

  const names = {};
  for (const t of targets) {
    const [file, name] = t.split("::");
    const sf = program.getSourceFile(join(root, file));
    // Overloaded functions declare the same name several times; the bridge
    // lowers the declaration with a body (the implementation/dispatcher).
    let decl = sf.statements.find(s => ts.isFunctionDeclaration(s) && s.name?.text === name && s.body)
      ?? sf.statements.find(s => ts.isFunctionDeclaration(s) && s.name?.text === name);
    if (!decl) {
      const v = sf.statements.filter(ts.isVariableStatement).flatMap(s => s.declarationList.declarations).find(d => d.name.getText() === name);
      const f = v?.initializer && (ts.isArrowFunction(v.initializer) || ts.isFunctionExpression(v.initializer)) ? v.initializer : null;
      if (!f) throw new Error(`no ${t}`);
      f.__top = name; decl = f;
    }
    names[t] = fnKey(decl);
    if (!done.has(fnKey(decl))) { done.set(fnKey(decl), null); queue.push(decl); }
  }
  while (queue.length) lowerFn(queue.shift());
  const defs = [...done.values(), ...extras];
  const prog = `def prog : Prog := fun fname => match fname with\n${[...done.keys()].filter(k => !asyncKeys.has(k)).map(k => `  | ${lean(k)} => some ${k}`).concat([...aliases].filter(([k]) => !done.has(k)).map(([k, v]) => `  | ${lean(k)} => some ${v}`)).join("\n")}\n  | _ => none`;
  const sources = [...decls].filter(([, d]) => d).map(([key, d]) => ({ key, file: relative(root, d.getSourceFile().fileName), name: d.__top ?? d.name.text }));
  // Every variable a loop can assign, through the loops nested in it.
  const defsOf = name => { const m = loopMeta.find(l => l.name === name); return m ? m.text : ""; };
  for (const l of loopMeta) {
    const seen = new Set([l.name]);
    let text = l.text;
    for (let grew = true; grew;) {
      grew = false;
      for (const m of text.matchAll(/\b(\w+_loop\d+)\b/g)) if (!seen.has(m[1])) { seen.add(m[1]); text += " " + defsOf(m[1]); grew = true; }
    }
    l.W = [...new Set([...(l.item ? [l.item] : []), ...[...text.matchAll(/\.set "([^"]+)"/g)].map(m => m[1])])];
    delete l.text;
  }
  const aprog = `def aprog : AProg := fun fname => match fname with\n${[...asyncKeys].map(k => `  | ${lean(k)} => some ${k}`).join("\n")}\n  | _ => none`;
  return { names, info, sources, loops: loopMeta, asyncKeys: [...asyncKeys],
    lean: eff ? `import Core\nimport CoreAsync\nopen Core Core.Async\nset_option maxRecDepth 100000\nnamespace Gen\n\n${defs.join("\n\n")}\n\n${prog}\n\n${aprog}\n\nend Gen\n`
      : `import Core\nopen Core\nset_option maxRecDepth 100000\nnamespace Gen\n\n${defs.join("\n\n")}\n\n${prog}\n\nend Gen\n` };
}
