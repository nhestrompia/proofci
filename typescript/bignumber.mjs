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
export function mathbnCtorOf(ts, checker, node) {
  let symbol = checker.getSymbolAtLocation(node);
  if (symbol && (symbol.flags & ts.SymbolFlags.Alias)) symbol = checker.getAliasedSymbol(symbol);
  if (!symbol || symbol.name !== "MathBN") return false;
  return Boolean((symbol.getDeclarations() ?? []).some(d => ts.isClassDeclaration(d) && !d.getSourceFile().isDeclarationFile));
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

// Rounding-mode constant names → `Js.RMode`, in `BigNumber.ROUND_*` order.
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
