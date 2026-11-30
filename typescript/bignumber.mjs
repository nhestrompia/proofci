// `bignumber.js` support — arbitrary-precision decimals as `Js.Dec`.
//
// A `BigNumber` (from the `bignumber.js` package, under its default
// configuration: `DECIMAL_PLACES = 20`, `ROUNDING_MODE = ROUND_HALF_UP`,
// `MODULO_MODE = ROUND_DOWN`) becomes a `Js.Dec` — an exact decimal the Lean model
// computes with the same rounding bignumber.js does. `BigNumber.config`,
// `BigNumber.clone` and any call that would read a changed configuration are
// refused: the model has one fixed global state, and a lookalike that reports
// the default while behaving differently must never stand in for it.
//
// Medusa's `MathBN` (`@medusajs/utils`) wraps these same operations and is
// supported where its class source is visible (a real `ClassDeclaration`).
//
// Detection is structural: `BigNumber` must resolve to the `bignumber.js`
// package's class declaration, and the installed package must be the pinned
// official release — it is the oracle the Node comparison settles decimals
// with, like `effect`'s integrity check.

import { createHash } from "node:crypto";
import { readFileSync, readdirSync } from "node:fs";
import { join } from "node:path";

// Per-file sha256 of the official release — its provenance (the npm registry's
// `dist.integrity`, matching the vendored tarball) is recorded beside it in
// `bignumber-11.1.5.provenance.json`.
const BIGNUMBER_MANIFEST = JSON.parse(readFileSync(new URL("./bignumber-11.1.5.manifest.json", import.meta.url), "utf8"));

const BIGNUMBER_FILE = /node_modules[\/\\]bignumber\.js[\/\\]/;

const seen = new Map();

// The path that makes `dir` not the official bignumber.js 11.1.5 (a changed,
// added or missing file), or null when the installed package matches it
// byte for byte.
export function bignumberIntegrity(dir) {
  if (seen.has(dir)) return seen.get(dir);
  let bad = null;
  const found = new Set(), queue = [""];
  while (queue.length && !bad) {
    const rel = queue.pop();
    for (const entry of readdirSync(join(dir, rel), { withFileTypes: true })) {
      const r = rel ? `${rel}/${entry.name}` : entry.name;
      if (entry.isDirectory()) { queue.push(r); continue; }
      if (!entry.isFile()) continue;
      found.add(r);
      if (!BIGNUMBER_MANIFEST[r]
          || createHash("sha256").update(readFileSync(join(dir, r))).digest("hex") !== BIGNUMBER_MANIFEST[r]) {
        bad = r;
        break;
      }
    }
  }
  if (!bad) for (const r in BIGNUMBER_MANIFEST) if (!found.has(r)) { bad = r; break; }
  seen.set(dir, bad);
  return bad;
}

// `type` is the `bignumber.js` package's `BigNumber` class, or false.
export function bignumberTypeOf(ts, type, checker, undef = false) {
  if (type?.isUnion?.()) return Boolean(type.types.length) && type.types.every(t => (undef && (t.flags & ts.TypeFlags.Undefined)) || bignumberTypeOf(ts, t, checker));
  let symbol = type?.symbol;
  if (!symbol && checker) symbol = checker.getApparentType(type)?.symbol;
  if (symbol?.name !== "BigNumber") return false;
  return Boolean((symbol.declarations ?? []).some(d => BIGNUMBER_FILE.test(d.getSourceFile().fileName)));
}

// `node` is an identifier (or property access) resolving to `bignumber.js`'s
// `BigNumber` class — `new BigNumber(x)`, `BigNumber(x)` and the `BigNumber.*`
// statics — or false.
export function bignumberCtorOf(ts, checker, node) {
  let symbol = checker.getSymbolAtLocation(node);
  if (symbol && (symbol.flags & ts.SymbolFlags.Alias)) symbol = checker.getAliasedSymbol(symbol);
  if (!symbol || symbol.name !== "BigNumber") return false;
  return Boolean((symbol.getDeclarations() ?? []).some(d => BIGNUMBER_FILE.test(d.getSourceFile().fileName)));
}

// `node` is an identifier resolving to a class declaration named `MathBN`
// (medusa's totals helper) whose source is visible — a real class, not an
// import's `.d.ts` echo — or false.
export function mathbnClassOf(ts, checker, node) {
  let symbol = checker.getSymbolAtLocation(node);
  if (symbol && (symbol.flags & ts.SymbolFlags.Alias)) symbol = checker.getAliasedSymbol(symbol);
  if (!symbol || symbol.name !== "MathBN") return false;
  return (symbol.getDeclarations() ?? []).find(d => ts.isClassDeclaration(d) && !d.getSourceFile().isDeclarationFile) ?? false;
}
export function mathbnCtorOf(ts, checker, node) {
  return Boolean(mathbnClassOf(ts, checker, node));
}

// Instance members → `Js.Dec` op and whether each argument is a decimal
// operand or a number (`places`/`exponent`) slot. `rm` marks the optional
// rounding-mode argument `bignumber.js` takes after the numeric one.
const OPS = {
  plus: "add", minus: "sub", times: "mul", multipliedBy: "mul",
  div: "div", dividedBy: "div",
  modulo: "mod", mod: "mod",
  negated: "negated", absoluteValue: "abs",
  minimum: "min", min: "min", maximum: "max", max: "max",
};
const PREDS = {
  isZero: "isZero", isNegative: "isNegative", isPositive: "isPositive",
  isInteger: "isInteger", isInt: "isInteger",
  isEqualTo: "eq", eq: "eq", isNotEqualTo: "neq",
  isLessThan: "lt", lt: "lt", isLessThanOrEqualTo: "le", lte: "le",
  isGreaterThan: "gt", gt: "gt", isGreaterThanOrEqualTo: "ge", gte: "ge",
};
const NUMERIC = { decimalPlaces: "dp", dp: "dp", pow: "pow", exponentiatedBy: "pow", integerValue: "integerValue", toFixed: "toFixed" };
const VALUE = { toNumber: "toNumber", valueOf: "toStringDec", toString: "toStringDec", toJSON: "toStringDec" };

// Instance members the model takes, the refused ones fail with a stable code.
export const METHODS = { ...OPS, ...PREDS, ...NUMERIC, ...VALUE };

// `x.method(...)` where `x` is a `BigNumber`, or false.
export function bignumberMethod(member) { return METHODS[member] ?? false; }

// `BigNumber.<static>` members the model takes.
export const STATICS = { min: "min", minimum: "min", max: "max", maximum: "max", sum: "sum" };

// Members whose refusal names the global-state code.
const CONFIG = new Set(["config", "clone", "set", "DEBUG"]);

// The reason a `BigNumber` call is refused, mirroring `refuseEffect`'s phrasing.
export function refuseBignumber(member) {
  if (CONFIG.has(member)) {
    return `the \`BigNumber.${member}\` call configures \`bignumber.js\` — the model pins its global state to the defaults (DECIMAL_PLACES 20, ROUND_HALF_UP)`;
  }
  if (member === "random") return "the `BigNumber.random` call is nondeterministic — pass the value in as an argument";
  return `the \`BigNumber.${member}\` static is not supported yet`;
}

// A `MathBN.<static>` member → how it is emitted.
// `fold` members take any count of decimal operands; `pred`/`wrap` the rest.
export const MATHBN = {
  add: "fold-add", sum: "fold-add", sub: "fold-sub", mult: "fold-mul", div: "fold-div",
  gt: "pred-gt", gte: "pred-ge", lt: "pred-lt", lte: "pred-le", eq: "pred-eq",
  min: "fold-min", max: "fold-max", abs: "wrap-abs", mod: "wrap-mod", exp: "wrap-pow",
  convert: "convert",
};

// ---- `MathBN` method bodies ----
//
// A `MathBN` name means nothing by itself — a look-alike `MathBN` whose `mult`
// rounds would get the wrong model. The translator only accepts a `MathBN`
// method when its *body* reduces, under a small grammar (local bindings, a
// single fold loop over the operands, `return`), to the operation the name is
// modelled as. `MathBN.convert` accepts every `BigNumberInput` form, so it is
// pinned to medusa's own normalized source instead of the grammar.
//
// The reduction produces { m, seed, items }: `m` is the `bignumber.js` method
// applied, `seed` the receiver or fold's initial value ({ arg i } or
// { num v }), `items` the remaining operands ({ args [...] } entries of
// { arg i } or a { rest from } element covering them all). `MathBN.convert(x)`
// and `new <ctor>(x)` are transparent — both coerce to a `BigNumber`, which
// the callsite's argument conversion already models.

// `bignumber.js` method aliases → a canonical name.
const BN_OP = {
  plus: "plus", minus: "minus", times: "times", multipliedBy: "times",
  div: "div", dividedBy: "div", modulo: "mod", mod: "mod",
  absoluteValue: "abs", abs: "abs", exponentiatedBy: "pow", pow: "pow",
  isGreaterThan: "gt", gt: "gt", isGreaterThanOrEqualTo: "ge", gte: "ge",
  isLessThan: "lt", lt: "lt", isLessThanOrEqualTo: "le", lte: "le",
  isEqualTo: "eq", eq: "eq",
};

// Medusa's `MathBN.convert`, whitespace- and comment-free: the pinned source
// `bignumber.js` coercion is checked against (`@medusajs/utils` totals/math.ts).
const MATHBN_CONVERT = `if(num==null){returnnewBigNumberJS(0)}letnum_=numif(numinstanceofBigNumber){num_=num.bigNumber!}elseif(numinstanceofBigNumberJS){num_=num}elseif(isDefined((numasBigNumberRawValue)?.value)){num_=newBigNumberJS((numasBigNumberRawValue).value)}elseif(typeofnum==="object"){num_=newBigNumberJS(num.toString())}else{num_=newBigNumberJS(numasBigNumberJS|number)}if(decimalPlaces!=null){num_=(num_asBigNumberJS).decimalPlaces(decimalPlaces)}returnnum_asBigNumberJS`;

// The method body, evaluated in a grammar wide enough for wrapper code:
// `const`/`let` bindings, `for..of` and indexed `for` folds over the rest
// operand, `return`. Returns the final expression tree or null.
// `recv` names the bignumber.js `BigNumber` class — directly, through
// parentheses, or a `const M = BigNumber` alias — so a same-named static on
// another class (`Prices.max`) is not mistaken for the extrema call.
function bignumberRecvOf(ts, checker, node) {
  let n = node;
  while (ts.isParenthesizedExpression(n)) n = n.expression;
  // `BigNumber` itself, or `BN.BigNumber` through a namespace import — the
  // constructor's own symbol resolution handles both.
  if (bignumberCtorOf(ts, checker, n)) return true;
  if (!ts.isIdentifier(n)) return false;
  // A `const M = BigNumber` alias: `const` only — a `let`/`var` may be
  // reassigned to a different implementation after its initializer ran.
  const decl = checker.getSymbolAtLocation(n)?.valueDeclaration;
  return Boolean(decl && ts.isVariableDeclaration(decl) && decl.initializer
    && ts.isVariableDeclarationList(decl.parent) && (decl.parent.flags & ts.NodeFlags.Const)
    && ts.isIdentifier(decl.initializer)
    && bignumberCtorOf(ts, checker, decl.initializer));
}
function mathbnBody(ts, method, checker) {
  const env = new Map();
  const params = new Map();
  method.parameters.forEach((p, i) => {
    if (ts.isIdentifier(p.name)) params.set(p.name.text, { i, rest: Boolean(p.dotDotDotToken) });
  });
  const deconv = e => { while (e?.t === "conv") e = e.a; return e; };
  const evalExpr = node => {
    if (ts.isParenthesizedExpression(node) || ts.isAsExpression(node)
        || (ts.isSatisfiesExpression && ts.isSatisfiesExpression(node))) return evalExpr(node.expression);
    if (ts.isIdentifier(node)) {
      if (env.has(node.text)) return env.get(node.text);
      const p = params.get(node.text);
      if (p) return p.rest ? { t: "rest", from: 0 } : { t: "arg", i: p.i };
      if (checker && bignumberCtorOf(ts, checker, node)) return { t: "bignumber" };
      return null;
    }
    if (ts.isNumericLiteral(node)) return { t: "num", v: Number(node.text) };
    if (ts.isPrefixUnaryExpression(node) && node.operator === ts.SyntaxKind.MinusToken
        && ts.isNumericLiteral(node.operand)) return { t: "num", v: -Number(node.operand.text) };
    if (ts.isNonNullExpression(node)) return evalExpr(node.expression);
    if (ts.isSpreadElement(node)) {
      const e = deconv(evalExpr(node.expression));
      return e?.t === "rest" ? e : null;
    }
    if (ts.isNewExpression(node)) {
      // `new BigNumber(x, radix)` parses in another base — only the
      // single-argument coercion is modelled.
      if (node.arguments && node.arguments.length > 1) return null;
      const a = node.arguments?.[0];
      return a ? { t: "conv", a: evalExpr(a) } : { t: "num", v: 0 };
    }
    if (ts.isElementAccessExpression(node)) {
      const obj = deconv(evalExpr(node.expression));
      const idx = node.argumentExpression;
      if (obj?.t !== "rest") return null;
      if (ts.isNumericLiteral(idx)) return { t: "arg", i: Number(idx.text) + obj.from };
      const v = deconv(evalExpr(idx));
      return v?.t === "item" ? { t: "item" } : null;
    }
    if (ts.isArrayLiteralExpression(node)) {
      const items = node.elements.map(evalExpr);
      return items.every(e => e) ? { t: "list", items } : null;
    }
    if (!ts.isCallExpression(node)) return null;
    const callee = node.expression;
    if (ts.isIdentifier(callee)) {
      // A bare `convert(x)` (destructured) coerces the same way — extra
      // arguments are conversion options the model does not carry.
      return node.arguments.length === 1 ? { t: "conv", a: evalExpr(node.arguments[0]) } : null;
    }
    if (!ts.isPropertyAccessExpression(callee)) return null;
    const m = callee.name.text;
    const recv = callee.expression;
    if (ts.isIdentifier(recv) && recv.text === "MathBN") {
      // `MathBN.convert(x, places)` rounds during coercion — only the plain
      // `convert(x)` form is modelled.
      if (m === "convert") return node.arguments.length === 1 ? { t: "conv", a: evalExpr(node.arguments[0]) } : null;
      const args = node.arguments.map(evalExpr);
      return args.every(a => a) ? { t: "ref", m, args } : null;
    }
    if (m === "map" && node.arguments.length === 1 && ts.isArrowFunction(node.arguments[0])) {
      const obj = deconv(evalExpr(recv));
      const fn = node.arguments[0];
      if (obj?.t !== "rest" || fn.parameters.length !== 1 || !ts.isIdentifier(fn.parameters[0].name)) return null;
      env.set(fn.parameters[0].name.text, { t: "item" });
      const e = deconv(evalExpr(fn.body));
      env.delete(fn.parameters[0].name.text);
      return e?.t === "item" ? obj : null;
    }
    const args = node.arguments.map(evalExpr);
    if (args.includes(null)) return null;
    if ((m === "minimum" || m === "maximum" || m === "min" || m === "max")
        && checker && bignumberRecvOf(ts, checker, recv)) return { t: "static", m, args };
    const r = evalExpr(recv);
    return r ? { t: "call", m, recv: r, args } : null;
  };
  const fold = (acc, m, item, restFrom) => {
    const seed = env.get(acc);
    if (!seed || deconv(item)?.t !== "item") return false;
    env.set(acc, { t: "fold", m, seed, items: { t: "rest", from: restFrom } });
    return true;
  };
  const update = st => {
    // `acc = acc.m(<item>)` — the fold step a loop body ends in.
    if (!ts.isExpressionStatement(st) || !ts.isBinaryExpression(st.expression)
        || st.expression.operatorToken.kind !== ts.SyntaxKind.EqualsToken) return false;
    const { left, right } = st.expression;
    if (!ts.isIdentifier(left) || !ts.isCallExpression(right) || !ts.isPropertyAccessExpression(right.expression)) return false;
    const recv = right.expression.expression;
    if (!ts.isIdentifier(recv) || recv.text !== left.text || right.arguments.length !== 1) return false;
    return fold(left.text, right.expression.name.text, evalExpr(right.arguments[0]), 0);
  };
  let result = null;
  for (const st of method.body.statements) {
    if (ts.isVariableStatement(st)) {
      for (const d of st.declarationList.declarations) {
        if (!ts.isIdentifier(d.name) || !d.initializer) return null;
        const e = evalExpr(d.initializer);
        if (!e) return null;
        env.set(d.name.text, e);
      }
      continue;
    }
    if (ts.isReturnStatement(st)) {
      if (result || !st.expression) return null;
      result = evalExpr(st.expression);
      if (!result) return null;
      continue;
    }
    if (ts.isForOfStatement(st)) {
      const obj = deconv(evalExpr(st.expression));
      if (obj?.t !== "rest" || !ts.isVariableDeclarationList(st.initializer)
          || st.initializer.declarations.length !== 1 || !ts.isIdentifier(st.initializer.declarations[0].name)) return null;
      const x = st.initializer.declarations[0].name.text;
      env.set(x, { t: "item" });
      const steps = (ts.isBlock(st.statement) ? st.statement.statements : [st.statement]);
      const ok = steps.every(s => ts.isVariableStatement(s)
        ? s.declarationList.declarations.every(d => ts.isIdentifier(d.name) && d.initializer && (env.set(d.name.text, evalExpr(d.initializer)), env.get(d.name.text)))
        : update(s));
      env.delete(x);
      if (!ok) return null;
      continue;
    }
    if (ts.isForStatement(st)) {
      // `for (let i = k; i < rest.length; i++) { ... acc = acc.m(rest[i]) }`
      const init = st.initializer;
      if (!ts.isVariableDeclarationList(init) || init.declarations.length !== 1
          || !ts.isIdentifier(init.declarations[0].name)
          || !ts.isNumericLiteral(init.declarations[0].initializer)) return null;
      const i = init.declarations[0].name.text, from = Number(init.declarations[0].initializer.text);
      const cond = st.condition, inc = st.incrementor;
      if (!ts.isBinaryExpression(cond) || cond.operatorToken.kind !== ts.SyntaxKind.LessThanToken
          || !ts.isIdentifier(cond.left) || cond.left.text !== i
          || !ts.isPropertyAccessExpression(cond.right) || cond.right.name.text !== "length"
          || deconv(evalExpr(cond.right.expression))?.t !== "rest"
          || !ts.isPostfixUnaryExpression(inc) || !ts.isIdentifier(inc.operand) || inc.operand.text !== i) return null;
      env.set(i, { t: "item" });
      const steps = (ts.isBlock(st.statement) ? st.statement.statements : [st.statement]);
      let ok = true, acc = null, m = null;
      for (const s of steps) {
        if (ts.isVariableStatement(s)) {
          if (s.declarationList.declarations.some(d => !ts.isIdentifier(d.name) || !d.initializer || (env.set(d.name.text, evalExpr(d.initializer)), !env.get(d.name.text)))) { ok = false; break; }
        } else if (ts.isExpressionStatement(s) && ts.isBinaryExpression(s.expression)
            && s.expression.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
          const { left, right } = s.expression;
          if (!ts.isIdentifier(left) || !ts.isCallExpression(right) || !ts.isPropertyAccessExpression(right.expression)
              || !ts.isIdentifier(right.expression.expression) || right.expression.expression.text !== left.text
              || right.arguments.length !== 1) { ok = false; break; }
          const item = evalExpr(right.arguments[0]);
          if (deconv(item)?.t !== "item" && deconv(item)?.t !== "arg") { ok = false; break; }
          if (acc && (acc !== left.text || m !== right.expression.name.text)) { ok = false; break; }
          acc = left.text; m = right.expression.name.text;
        } else { ok = false; break; }
      }
      env.delete(i);
      if (!ok || !acc || !env.get(acc)) return null;
      env.set(acc, { t: "fold", m, seed: env.get(acc), items: { t: "rest", from } });
      continue;
    }
    return null;
  }
  return result;
}

// The reduced body as { m, seed, items } — `seed` is the receiver or fold's
// initial value, `items` the operands after it.
function mathbnShape(e) {
  while (e?.t === "conv") e = e.a;
  if (!e) return null;
  if (e.t === "ref") {
    // `return MathBN.add(0, ...nums)` delegates: inline the fold it names.
    const inner = { add: "plus", sub: "minus", mult: "times", div: "div" }[e.m];
    if (!inner || e.args.length < 2) return null;
    return { m: inner, seed: e.args[0], items: e.args.slice(1) };
  }
  if (e.t === "call") {
    // Arithmetic and comparison methods take one operand plus an optional
    // radix — a second argument is a base, not an operand (`a.times(b, base)`),
    // so a wrapper that forwards it computes something else.
    const arity = { plus: 1, minus: 1, times: 1, div: 1, mod: 1, pow: 1,
      gt: 1, ge: 1, lt: 1, le: 1, eq: 1, abs: 0 }[BN_OP[e.m]];
    if (arity !== undefined && e.args.length > arity) return null;
    return { m: e.m, seed: e.recv, items: e.args };
  }
  if (e.t === "fold") return { m: e.m, seed: e.seed, items: [e.items] };
  if (e.t === "static") return { m: STATICS[e.m] ?? e.m, seed: null, items: e.args };
  return null;
}

const deconvE = e => { while (e?.t === "conv") e = e.a; return e; };
const isArg = (e, i) => deconvE(e)?.t === "arg" && deconvE(e).i === i;
const isNum = (e, v) => deconvE(e)?.t === "num" && deconvE(e).v === v;
// `items` covers every operand from index `from`: the rest parameter itself or
// a literal list of the remaining arguments.
const covers = (items, from) => items.length === 1 && deconvE(items[0])?.t === "rest" && deconvE(items[0]).from === from
  || items.length === 1 && deconvE(items[0])?.t === "list" && deconvE(items[0]).items.every((e, k) => isArg(e, from + k))
  || items.every((e, k) => isArg(e, from + k));

// What each modelled `MathBN` name must reduce to: `m` the canonical op, the
// seed it may start from, and the operand indexes the items must cover.
const MATHBN_BODIES = {
  add: s => s.m === "plus" && (isNum(s.seed, 0) && covers(s.items, 0) || isArg(s.seed, 0) && covers(s.items, 1)),
  sum: s => s.m === "plus" && (isNum(s.seed, 0) && covers(s.items, 0) || isArg(s.seed, 0) && covers(s.items, 1)),
  sub: s => s.m === "minus" && isArg(s.seed, 0) && covers(s.items, 1),
  mult: s => s.m === "times" && isArg(s.seed, 0) && covers(s.items, 1),
  div: s => s.m === "div" && isArg(s.seed, 0) && covers(s.items, 1),
  abs: s => s.m === "abs" && isArg(s.seed, 0) && s.items.length === 0,
  mod: s => s.m === "mod" && isArg(s.seed, 0) && covers(s.items, 1),
  exp: s => s.m === "pow" && isArg(s.seed, 0) && covers(s.items, 1),
  min: s => s.m === "min" && covers(s.items, 0),
  max: s => s.m === "max" && covers(s.items, 0),
  gt: s => s.m === "gt" && isArg(s.seed, 0) && covers(s.items, 1),
  gte: s => s.m === "ge" && isArg(s.seed, 0) && covers(s.items, 1),
  lt: s => s.m === "lt" && isArg(s.seed, 0) && covers(s.items, 1),
  lte: s => s.m === "le" && isArg(s.seed, 0) && covers(s.items, 1),
  eq: s => s.m === "eq" && isArg(s.seed, 0) && covers(s.items, 1),
};

// `classDecl`'s `MathBN.<name>` computes the operation the name is modelled as
// (its `MATHBN` value), or false. `convert` is pinned to medusa's normalized
// source — the `BigNumberInput` coercion is wider than the grammar.
export function mathbnSemantics(ts, classDecl, name, checker) {
  const method = classDecl.members.find(m => ts.isMethodDeclaration(m) && ts.isIdentifier(m.name)
    && m.name.text === name && m.body && (m.modifiers ?? []).some(x => x.kind === ts.SyntaxKind.StaticKeyword));
  if (!method?.body) return false;
  // `defaultsFrom` is the first operand position with an initializer: a call
  // that omits it (like `max(amount)` on `max(a, floor = 0)`) runs a different
  // operation than the model, so that callsite is refused — explicit calls are
  // still translated.
  const defaultsFrom = method.parameters.findIndex(prm => prm.initializer);
  const arity = { defaultsFrom };
  if (name === "convert") {
    const normalized = method.body.getText().replace(/^[{]|[}]$/g, "")
      .replace(/\/\/[^\n]*|\/\*[\s\S]*?\*\//g, "").replace(/\s+/g, "");
    return normalized === MATHBN_CONVERT && { op: MATHBN[name], ...arity };
  }
  let shape;
  try {
    shape = mathbnShape(mathbnBody(ts, method, checker));
  } catch {
    return false;
  }
  if (!shape) return false;
  shape.m = BN_OP[shape.m] ?? shape.m;
  return MATHBN_BODIES[name]?.(shape) ? { op: MATHBN[name], ...arity } : false;
}
export const RMODES = {
  ROUND_UP: "up", ROUND_DOWN: "down", ROUND_CEIL: "ceil", ROUND_FLOOR: "floor",
  ROUND_HALF_UP: "halfUp", ROUND_HALF_DOWN: "halfDown", ROUND_HALF_EVEN: "halfEven",
  ROUND_HALF_CEIL: "halfCeil", ROUND_HALF_FLOOR: "halfFloor",
};
export const RMODE_VALUES = ["up", "down", "ceil", "floor", "halfUp", "halfDown", "halfEven", "halfCeil", "halfFloor"];

// `node` is `BigNumber.ROUND_*` and returns the `Js.RMode` name, or false.
export function rmodeOf(ts, checker, node) {
  node = ts.isParenthesizedExpression(node) ? node.expression : node;
  if (!ts.isPropertyAccessExpression(node) || !ts.isIdentifier(node.expression)) return false;
  const mode = RMODES[node.name.text];
  return mode && bignumberCtorOf(ts, checker, node.expression) ? mode : false;
}
