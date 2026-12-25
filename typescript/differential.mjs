// Runs translated functions in Node on generated inputs and writes a Lean file
// that replays them against the model. The two must agree wherever the model
// returns a value. A disagreement means the translator or the runtime is wrong.
//
// Usage: node differential.mjs <config.json>
//   config: { root, out, module, signatures, files, imports, cases }

import { closeSync, existsSync, mkdirSync, openSync, readFileSync, readdirSync, realpathSync, renameSync, statSync, writeFileSync, writeSync } from "node:fs";
import { createRequire } from "node:module";
import { createHash } from "node:crypto";
import { dirname, isAbsolute, join, posix, relative, resolve } from "node:path";
import { fileURLToPath, pathToFileURL } from "node:url";
import ts from "typescript";
import { protectedPaths } from "./paths.mjs";
import { effectIntegrity, SCHEMA_OPS } from "./effect.mjs";
import { remedaHelperFile, remedaHelperFiles } from "./remeda.mjs";
import { bignumberIntegrity } from "./bignumber.mjs";
import {
  cloneInput, collectInputGraph, constantValue, decodeValue, encodeValue, keyOk, makeError, UNKNOWN_POOL, unknownTerm, unknownValue,
  minimizeCounterexample, outcomeFailureClass, sameValue, show,
} from "./shrink-core.mjs";
export { decodeValue, encodeValue, keyOk, minimizeCounterexample, outcomeFailureClass, validValue } from "./shrink-core.mjs";

const MAX = Number.MAX_SAFE_INTEGER;
const DBL_EDGES = [NaN, Infinity, -Infinity, -0, 0.1, 0.2, 0.5, -0.5, 2 ** 53, 2 ** 53 - 1, -(2 ** 53), 5e-324,
  1.7976931348623157e308, Number.EPSILON, 0.49999999999999994, -0.49999999999999994, 1 / 3];
const EDGES = [0, 1, -1, 2, -2, 3, 7, 10, -10, 100, 500, 1000, 9999, 10000, 10001, 94906265, 94906266, 2 ** 31, 2 ** 32, 2 ** 52, MAX - 1, MAX, -MAX];
const BOUNDED_SCALAR_LIMIT = 1024;
const BOUNDED_EDGES = [...new Set([...EDGES.filter(x => Math.abs(x) <= BOUNDED_SCALAR_LIMIT), -BOUNDED_SCALAR_LIMIT, BOUNDED_SCALAR_LIMIT])];
const VALUE_WORK_LIMIT = 160;

const TEXTS = ["", "a", "b", "abc", " x ", "A-b", "a,b,c", ",", ",,", "Hello World", "é", "😀", "a😀b", "\ud800", "ÄB", "\t\n", "12", "$&", " 42 ", "-7", "+3", "007", "-0", "1e3", "0x1F", "1.5", "9007199254740993"];

// Code units for generated strings: ASCII, and halves of a surrogate pair that may or may not meet.
const UNITS = ["a", "b", "x", "A", "Z", "0", "7", " ", "\t", "\n", "-", "_", ",", ";", ".", "é", "\ud83d", "\ude00", "😀"];

// Every object of a class or library type the test makes gets its own number, which is also how the Lean
// side names it (`Js.Handle.mk n`). The same number is the same object.
let handles = 0;

// Whether a value of `type` can hold the type it sits in (`{ kind: "recursive" }` names that type).
// Whether a value of `type` can hold a recursive one, through any field (types that hold each
// other recur through a record or union described in full); and whether it must.
const recurs = type => type.kind === "recursive"
  || ["array", "set"].includes(type.kind) && recurs(type.item)
  || type.kind === "optional" && recurs(type.inner)
  || ["dict", "map"].includes(type.kind) && recurs(type.value)
  || type.kind === "union" && type.options.some(recurs)
  || type.kind === "record" && type.fields.some(f => recurs(f.type))
  || type.kind === "tuple" && type.elements.some(recurs)
  || type.kind === "tagged" && type.variants.some(v => v.fields.some(f => recurs(f.type)));
const mustRecur = type => type.kind === "recursive"
  || type.kind === "tuple" && type.elements.some(mustRecur)
  || type.kind === "record" && type.fields.some(f => !f.omittable && mustRecur(f.type))
  || type.kind === "union" && type.options.every(mustRecur)
  || type.kind === "tagged" && type.variants.every(v => v.fields.some(f => mustRecur(f.type)));
// How deep a recursive value is generated: below this, a recursive field is empty where it can be.
const DEPTH = 3;

const finiteInhabitantProblem = type => {
  const { defs, refs } = collectInputGraph(type);
  if (!refs.size) return null;
  const inhabited = new Map([...defs.keys()].map(key => [key, false]));
  const evalType = item => {
    switch (item.kind) {
      case "recursive": return inhabited.get(item.lean) ?? false;
      case "union": return item.options.some(evalType);
      case "record": return item.fields.every(f => f.omittable || evalType(f.type));
      case "tuple": return item.elements.every(evalType);
      case "tagged": return item.variants.some(v => v.fields.every(f => evalType(f.type)));
      case "array": case "set": case "map": case "dict": case "optional": return true;
      default: return true;
    }
  };
  for (let changed = true; changed;) {
    changed = false;
    for (const [key, definition] of defs) {
      if (!inhabited.get(key) && evalType(definition)) {
        inhabited.set(key, true);
        changed = true;
      }
    }
  }
  const bad = [...new Set([...refs].filter(key => !defs.has(key) || !inhabited.get(key)))];
  if (bad.length || !evalType(type))
    return `the recursive input type has no finite inhabitant (${bad[0] ?? "the root type"} would need another recursive value at every end)`;
  return null;
};

// `small` generates boundary-shaped values (empty arrays and strings, 0/1,
// literal-hypothesis values): the first cases of a target are small, so a
// hypothesis with a trivial witness (`xs = []`, two empty strings) is
// exercised even when random generation would never hit it.
export function generator(seed, literals = {}, small = false, bounded = false) {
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
  const usableNumberLiterals = bounded ? numberLiterals.filter(x => Math.abs(x) <= BOUNDED_SCALAR_LIMIT) : numberLiterals;
  const stringLiterals = (literals.strings ?? []).filter(s => typeof s === "string");
  const number = () => {
    if (small) return smallChoice([0, 1, -1, 2]);
    const shape = next();
    if (bounded) {
      if (shape < 0.55) return Math.floor(next() * 2001) - 1000;
      if (shape < 0.85) return pick(BOUNDED_EDGES);
      return Math.floor((next() - 0.5) * 2 * BOUNDED_SCALAR_LIMIT);
    }
    if (shape < 0.45) return Math.floor(next() * 2001) - 1000;
    if (shape < 0.75) return pick(EDGES);
    if (shape < 0.9) return Math.floor(next() * 200_000_001) - 100_000_000;
    return Math.floor((next() - 0.5) * 2 * MAX);
  };
  const dbl = () => {
    if (small) return smallChoice([0, 1, -1, 0.5, -0]);
    const shape = next();
    if (shape < 0.3) return number();
    if (shape < 0.5) return pick(bounded ? DBL_EDGES.filter(x => Number.isFinite(x) && Math.abs(x) <= BOUNDED_SCALAR_LIMIT) : DBL_EDGES);
    if (shape < 0.7) return (next() - 0.5) * 200;
    return next() < 0.5 ? number() / 7 : (next() - 0.5) * (bounded ? BOUNDED_SCALAR_LIMIT : 1e308);
  };
  const defs = new Map();
  let depth = 0, smallBits = 0;
  // Deterministic small cases read successive seed bits for each choice, so a
  // boundary value is not accidentally correlated with the optional/record
  // presence decision that happens to use the same bit.
  const smallValue = width => {
    const value = Math.floor(seed / (2 ** smallBits)) % (2 ** width);
    smallBits += width;
    return value;
  };
  const smallChoice = list => list[smallValue(Math.max(1, Math.ceil(Math.log2(list.length)))) % list.length];
  const deep = type => depth >= DEPTH && recurs(type);
  // Hypotheses often equate two parts of the input (`a.type = b.type`,
  // `e.entity1.teamId = e.entity2.teamId`). Independent random values almost
  // never satisfy them, so a leaf value already generated in this case is
  // sometimes reused for the next leaf of the same kind.
  const pool = new Map();
  const POOLED = new Set(["number", "double", "string", "bigint", "enum"]);
  const pooled = (type, make) => {
    if (!POOLED.has(type.kind)) return make();
    const key = type.kind === "enum" ? `enum:${type.lean ?? ""}` : type.kind;
    const seen = pool.get(key) ?? [];
    // Small cases collapse each kind to one value, so a hypothesis equating
    // two inputs or fields (`a.type = b.type`) always has a witness there.
    if (seen.length && next() < (small ? 1 : 0.4)) return pick(seen);
    const made = make();
    seen.push(made);
    pool.set(key, seen);
    return made;
  };
  // A decimal as a `bignumber.js` literal string — integers to ~30 fractional
  // digits, biased to `.5` endings (the rounding boundary), zeros and
  // negatives, which is where the rounding modes diverge.
  const decimal = () => {
    if (next() < 0.12) return "0";
    // Wide magnitudes: `EXPONENTIAL_AT` edges, huge and tiny values — the
    // model must fail or match exactly where `bignumber.js` prints exponents.
    // (Emitted in fixed notation so the generated literal parses everywhere.)
    if (!small && next() < 0.15) {
      const m = String(1 + Math.floor(next() * 999999));
      const e = Math.floor(next() * 60) - 30;
      const s = e >= 0 ? m + "0".repeat(e)
        : -e >= m.length ? `0.${"0".repeat(-e - m.length)}${m}`
        : `${m.slice(0, m.length - -e)}.${m.slice(m.length - -e)}`;
      return next() < 0.4 ? `-${s}` : s;
    }
    const digit = () => String(Math.floor(next() * 10));
    const intLen = Math.floor(next() * (small ? 3 : 12));
    const int_ = intLen ? Array.from({ length: intLen }, digit).join("").replace(/^0+/, "") || "0" : String(Math.floor(next() * 10));
    const fracLen = Math.floor(next() * (small ? 4 : 30));
    let s = int_;
    if (fracLen || next() > 0.5) s += "." + Array.from({ length: fracLen }, digit).join("") + (next() > 0.45 ? "5" : "");
    // Never `-0`: `bignumber.js` keeps its sign (isNegative reports it) and the
    // `Js.Dec` model cannot, so the two would disagree on an input, not a bug.
    return next() < 0.4 && !/^0+(\.0+)?$/.test(s) ? `-${s}` : s;
  };
  let generating = false, work = 0, unknowns = 0;
  const value = type => {
    if (generating) return makeValue(type);
    generating = true;
    work = 0;
    try { return makeValue(type); } finally { generating = false; }
  };
  const expansionCost = type => type.kind === "recursive" || ["array", "map", "dict", "set", "record", "tagged", "tuple"].includes(type.kind) ? 1 : 0;
  const cheapest = types => types.reduce((best, type) => expansionCost(type) < expansionCost(best) ? type : best, types[0]);
  const makeValue = type => {
    work += 1;
    const exhausted = work >= VALUE_WORK_LIMIT;
    switch (type.kind) {
      case "number": return pooled(type, () => usableNumberLiterals.length && next() < (small ? 0.6 : 0.35) ? pick(usableNumberLiterals) : number());
      case "decimal": return pooled(type, decimal);
      case "double": return pooled(type, () => usableNumberLiterals.length && next() < 0.15 ? pick(usableNumberLiterals) : dbl());
      case "boolean": return small ? smallChoice([true, false]) : next() < 0.5;
      case "bigint": return pooled(type, () => BigInt(number()) * (next() < 0.2 && !small && !bounded ? 1000000007n : 1n));
      case "void": return undefined;
      // Case `i` starts at pool entry `i`, so the first cases meet every
      // `typeof` result and an instance of every class `instanceof` may name.
      case "unknown": return unknownValue(UNKNOWN_POOL[(seed % 1000 + unknowns++) % UNKNOWN_POOL.length]);
      case "generic": return pooled({ kind: "number" }, number);
      case "string": return pooled(type, () => stringLiterals.length && next() < (small ? 0.6 : 0.35) ? pick(stringLiterals)
        : small ? smallChoice(["", "a", "b"])
        : next() < 0.5 ? pick(TEXTS) : Array.from({ length: Math.floor(next() * 9) }, () => pick(UNITS)).join(""));
      case "map": return new Map(Array.from({ length: exhausted || deep(type.value) ? 0 : small ? Math.floor(next() * 2) : Math.floor(next() * 5) }, () => [value(type.key), value(type.value)]));
      case "dict": return Object.fromEntries(Array.from({ length: exhausted || deep(type.value) ? 0 : small ? Math.floor(next() * 2) : Math.floor(next() * 5) }, () => [pick(KEYS), value(type.value)]));
      case "set": return new Set(Array.from({ length: exhausted || deep(type.item) ? 0 : small ? Math.floor(next() * 2) : Math.floor(next() * 5) }, () => value(type.item)));
      case "array": return Array.from({ length: exhausted || deep(type.item) || next() < (small ? 0.6 : 0.15) ? 0 : Math.floor(next() * (depth ? 4 : small ? 2 : 7)) }, () => value(type.item));
      case "optional": {
        const missing = type.both ? (next() < 0.5 ? null : undefined) : type.nothing === "null" ? null : undefined;
        const present = () => value(type.inner);
        // Nested Options use successive small-case seed bits, so the first
        // deterministic cases cover present/missing combinations at every
        // layer instead of correlating all layers on the same bit.
        if (small && !type.both && !exhausted && !deep(type.inner)) {
          return smallValue(1) ? missing : present();
        }
        return next() < 0.45 || exhausted || deep(type.inner) ? missing : present();
      }
      case "tuple": return type.elements.map(value);
      case "recursive": {
        depth += 1;
        try { return value(defs.get(type.lean)); } finally { depth -= 1; }
      }
      case "enum": return pick(type.tags).tag;
      case "handle": return { __proofciHandle: handles += 1, __class: type.name };
      case "constant": return constantValue(type);
      case "template": return type.prefix + value({ kind: "string" }) + type.suffix;
      case "union": {
        const ends = type.options.filter(option => !mustRecur(option));
        const arms = depth >= DEPTH && ends.length ? ends : type.options;
        return value(exhausted ? cheapest(arms) : pick(arms));
      }
      case "record": {
        defs.set(type.lean, type);
        return Object.fromEntries(type.fields.flatMap(f => {
          const cutOff = exhausted || depth >= DEPTH && recurs(f.type);
          const mayPresentUndefined = f.omittable && f.type.kind === "optional" && f.type.presentUndefined !== false
            && (f.type.both || f.type.nothing === "undefined");
          const omission = small ? smallChoice(mayPresentUndefined ? [0, 1, 2, 3] : [0, 1]) : undefined;
          const omit = small ? omission === 1 : next() < 0.35;
          if (f.omittable && (cutOff || omit)) return [];
          // Small cases cycle through present, omitted and — where the type admits
          // it — a present `undefined`, rather than correlating the last two away.
          if (small && mayPresentUndefined && omission === 2) return [[f.name, undefined]];
          // The translator's exact-optional field encoding has no present-undefined
          // input; behaviour signatures that do admit it leave the flag absent.
          const presentType = f.omittable && f.type.kind === "optional" && f.type.presentUndefined === false ? f.type.inner : f.type;
          return [[f.name, value(presentType)]];
        }));
      }
      case "tagged": {
        defs.set(type.lean, type);
        // The translator refuses a recursive type with no variant that ends.
        const ends = type.variants.filter(v => v.fields.every(f => !mustRecur(f.type)));
        const variants = depth >= DEPTH && ends.length ? ends : type.variants;
        const variant = exhausted
          ? variants.reduce((best, item) => item.fields.length < best.fields.length ? item : best, variants[0])
          : pick(variants);
        return { kind: variant.tag, ...Object.fromEntries(variant.fields.map(f => [f.name, value(f.type)])) };
      }
      default: throw new Error(`no generator for ${type.kind}`);
    }
  };
  return value;
}

const KEYS = ["a", "b", "id", "name", "x1", "Key", "a b", "0", "12", "toString", "__proto__", "é"];

// The Lean spelling of a JavaScript value, or undefined if it isn't of `type`.
const onPath = new Set();
export function term(type, value, defs = new Map()) {
  const at = (inner, v) => term(inner, v, defs);
  switch (type.kind) {
    case "unknown":
      return unknownTerm(value);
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
    case "error":
      // The model's exception domain is exactly the two observable fields every built-in
      // `Error` carries. Extra/error-cause fields and non-`Error` thrown values stay unmodelled.
      return value instanceof Error ? `({ «name» := ${text(value.name)}, message := ${text(value.message)} } : Js.Exn)` : undefined;
    case "bigint":
      return typeof value === "bigint" ? `(${value} : Int)` : undefined;
    case "decimal": {
      // Inputs are literal strings; results come back as the real `BigNumber`.
      const s = typeof value === "string" ? value : value?._isBigNumber ? value.toFixed() : undefined;
      const m = s === undefined ? null : /^(-?)(\d+)(?:\.(\d+))?$/.exec(s);
      if (!m) return undefined;
      let scaled = BigInt(m[2] + (m[3] ?? "")), exp = m[3]?.length ?? 0;
      if (m[1]) scaled = -scaled;
      while (exp > 0 && scaled % 10n === 0n) { scaled /= 10n; exp -= 1; }
      return `({ scaled := (${scaled}), exp := (${exp}) } : Js.Dec)`;
    }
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
    case "tuple": {
      if (!Array.isArray(value) || value.length !== type.elements.length) return undefined;
      const parts = type.elements.map((element, index) => at(element, value[index]));
      if (parts.includes(undefined)) return undefined;
      if (!parts.length) return "()";
      if (parts.length === 1) return parts[0];
      return `(${parts.join(", ")})`;
    }
    case "optional": {
      // An `effect` `Option` from Node (a result, or an argument the program passed) reads
      // as the generated `undefined`/value it was materialized from.
      if (type.effectOption && isEffectOption(value)) value = value._tag === "None" ? undefined : value.value;
      // A scripted `Option` input written as `null` (JSON has no `undefined`) is `Option.none()` too.
      if (type.effectOption && value === null) value = undefined;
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

// Exact trace equality for replay. Declared effect calls must have the same
// answer and event-loop timing; strict undeclared calls carry no answer or
// timing, but their identity and arguments are still observable trace data.
const sameTraceCall = (actual, expected) => {
  if (!actual || !expected || actual.id !== expected.id) return false;
  const aa = actual.args ?? [], ea = expected.args ?? [];
  if (aa.length !== ea.length || !aa.every((item, index) => sameValue(item, ea[index]))) return false;
  if (expected.answer !== undefined) {
    return actual.answer !== undefined && sameValue(actual.answer, expected.answer)
      && actual.turns === expected.turns;
  }
  return actual.answer === undefined;
};
const sameTrace = (actual, expected) => actual.length === expected.length
  && actual.every((call, index) => sameTraceCall(call, expected[index]));
const encodeAnswer = answer => {
  if (!answer) return undefined;
  if ("reject" in answer) return { kind: answer.kind, reject: encodeValue(answer.reject), ...(answer.sync === true ? { sync: true } : {}) };
  if ("failed" in answer) return { failed: encodeValue(answer.failed) };
  return { value: encodeValue(answer.value) };
};
const decodeAnswer = answer => {
  if (!answer) return undefined;
  if ("reject" in answer) return { kind: answer.kind, reject: decodeValue(answer.reject), ...(answer.sync === true ? { sync: true } : {}) };
  if ("failed" in answer) return { failed: decodeValue(answer.failed) };
  return { value: decodeValue(answer.value) };
};
const encodeTrace = trace => trace.map(call => ({
  id: call.id,
  args: (call.args ?? []).map(encodeValue),
  ...(call.answer ? { answer: encodeAnswer(call.answer) } : {}),
  ...(call.turns !== undefined ? { turns: call.turns } : {}),
}));
const decodeTrace = trace => (trace ?? []).map(call => ({
  id: call.id,
  args: (call.args ?? []).map(decodeValue),
  answer: decodeAnswer(call.answer),
  turns: Number.isSafeInteger(call.turns) ? call.turns : 0,
}));

// Stands in for code the targets don't reach. Those modules may only be loaded by
// something else in the file, so a stand-in has to survive any use at load time.
const STAND_IN = `const stub = new Proxy(function () {}, {
  get: (_, key) => (key === Symbol.toPrimitive ? () => 0 : stub),
  apply: () => stub,
  construct: () => stub,
});
export default stub;
`;

// A verified remeda `purry`/`purryN` helper import is part of the model — the
// dispatch semantics under test. Node runs the real, hash-verified helper (and
// its verified imports), transpiled to .mjs beside the rewritten modules, so
// wrong-arity errors and every dispatch rule are remeda's own.
const PURRY_FILE = /purry(ByArity|WithLazyByArity)?\.tsx?$/;

// `await import()` thenable-assimilates the namespace it resolves with: a module that
// exports a callable `then` is invoked as the promise's resolver and never settles. A
// one-line probe re-exports the namespace under a safe name, so the promise resolves
// with the probe's own namespace, which has no `then`.
let probes = 0;
const loadModule = async (out, modulePath) => {
  const probe = join(out, `__probe${probes++}.mjs`);
  writeFileSync(probe, `import * as ns from ${JSON.stringify(pathToFileURL(modulePath).href)};\nexport const __ns = ns;\n`);
  return (await import(pathToFileURL(probe))).__ns;
};

// A file's emitted module path: `../other-pkg/x.ts` (a file a workspace package resolved
// outside the package root) is normalized to a path inside `out`, or imports and stand-ins
// would be written and referenced outside it.
const safeParts = file => file.split("/")
  .filter(part => part !== "." && part !== "")
  // `..` becomes `__up` and a literal `__up*` doubles its prefix, so two different
  // source paths can never collide and nothing escapes the output directory.
  .map(part => part === ".." ? "__up" : part.startsWith("__up") ? `__up${part}` : part);
const module_ = file => safeParts(file.replace(/\.(mts|cts|js|jsx|mjs|cjs)$/, "$&.mjs")
  .replace(/\.tsx?$/, ".mjs")).join("/");
// A copied CommonJS file keeps its own name and relative layout, so its string
// `require("./helper")` resolves exactly as it did in the checkout.
const copiedModule_ = file => safeParts(file).join("/");

const packagePath = path => path.split(/[\\/]/).includes("node_modules");

// A copied runtime dependency is project-local only when its real path stays
// under the compared root. A symlink or `../` escape is outside code and must
// not execute here.
const insideComparedProject = (root, path) => {
  const rel = relative(root, path);
  return rel !== "" && rel !== ".." && !rel.startsWith("../") && !rel.startsWith("..\\") && !isAbsolute(rel);
};

// The runtime file a declaration file describes. TypeScript's type resolution
// prefers `types.d.ts`; Node's runtime resolution loads `types.js` beside it.
const declarationImplementationPath = file => {
  const match = /^(.*)\.d\.(ts|mts|cts)$/.exec(file);
  if (!match) return undefined;
  const extension = { ts: ".js", mts: ".mjs", cts: ".cjs" }[match[2]];
  return `${match[1]}${extension}`;
};

const declarationImplementation = file => {
  const candidate = declarationImplementationPath(file);
  return candidate && existsSync(candidate) ? realpathSync(candidate) : undefined;
};

const nearestPackageType = file => {
  for (let dir = dirname(file); ; dir = dirname(dir)) {
    const manifest = join(dir, "package.json");
    if (existsSync(manifest)) {
      try { return JSON.parse(readFileSync(manifest, "utf8")).type; } catch { return undefined; }
    }
    if (dirname(dir) === dir) return undefined;
  }
};

// `.mjs` is always ESM and `.cjs` always CommonJS. A `.js` runtime counterpart
// follows the nearest package manifest, exactly as Node does.
const commonJsFile = file => file.endsWith(".cjs")
  || file.endsWith(".js") && nearestPackageType(file) !== "module";

const scriptKind = file => file.endsWith(".tsx") ? ts.ScriptKind.TSX
  : file.endsWith(".jsx") ? ts.ScriptKind.JSX
  : /\.[cm]?js$/.test(file) ? ts.ScriptKind.JS : ts.ScriptKind.TS;

// Literal `require` calls in one source file, plus the first reason its loading
// cannot be isolated statically. The caller decides whether that reason is
// fatal (copied runtime code) or only a limit on dependency discovery.
function staticRequireCalls(text, file, source = ts.createSourceFile(file, text, ts.ScriptTarget.ES2022, true, scriptKind(file))) {
  const calls = [];
  let problem = null;
  const scan = node => {
    if (ts.isCallExpression(node) && node.expression.kind === ts.SyntaxKind.ImportKeyword)
      problem ??= "dynamic import";
    else if (ts.isIdentifier(node) && node.text === "require"
        && !(ts.isCallExpression(node.parent) && node.parent.expression === node))
      problem ??= "indirect require";
    else if (ts.isCallExpression(node) && ts.isIdentifier(node.expression) && node.expression.text === "require") {
      const argument = node.arguments[0];
      if (!argument || !ts.isStringLiteral(argument)) problem ??= "dynamic require";
      else calls.push({ spec: argument.text, start: argument.getStart(source), end: argument.end });
    }
    ts.forEachChild(node, scan);
  };
  scan(source);
  return { calls, problem };
}

function resolveLiteralRequire(spec, containing) {
  try { return { path: realpathSync(createRequire(containing).resolve(spec)) }; }
  catch (error) { return { error }; }
}

function resolveLiteralEsm(spec, containing) {
  const failure = message => ({ error: new Error(message) });
  let url;
  try {
    url = /^file:/i.test(spec) ? new URL(spec) : new URL(spec, pathToFileURL(containing));
  } catch (error) {
    return { error };
  }
  if (url.protocol !== "file:") return failure(`${spec} is not a local file specifier`);
  if (url.username || url.password || (url.hostname && url.hostname !== "localhost"))
    return failure(`${spec} uses a file URL host, which is not supported here`);
  if (url.search || url.hash)
    return failure(`${spec} uses a query string or fragment, whose module identity cannot be preserved`);
  // realpathSync can erase a trailing slash that Node treats as a directory import.
  if (url.pathname.endsWith("/")) return failure(`${spec} is a directory import`);
  if (/%2f|%5c/i.test(url.pathname)) return failure(`${spec} contains an encoded slash or backslash`);
  let candidate;
  try { candidate = fileURLToPath(url); }
  catch (error) { return { error }; }
  let path;
  try { path = realpathSync(candidate); }
  catch (error) { return { error }; }
  if (!statSync(path).isFile()) return failure(`${spec} does not resolve to a regular file`);
  if (!/\.(?:js|mjs|cjs)$/.test(path)) return failure(`${spec} resolves to a file type this comparison cannot isolate`);
  return { path };
}

const localEsmSpecifier = spec => spec === "." || spec === ".." || spec.startsWith("./") || spec.startsWith("../") || spec.startsWith("/") || /^file:/i.test(spec);

// The specifier a copied CommonJS file must use to reach the same copied file
// Node resolved in the checkout, whatever directory entry point or symlink the
// source spelling used.
function copiedRequireSpecifier(importer, dependency) {
  const spec = posix.relative(dirname(copiedModule_(importer)), copiedModule_(dependency));
  return spec === "." || spec === ".." || spec.startsWith("./") || spec.startsWith("../") ? spec : `./${spec}`;
}

function emittedEsmSpecifier(spec) {
  const encoded = spec.split("/").map(part => encodeURIComponent(part)).join("/");
  return encoded.startsWith("./") || encoded.startsWith("../") ? encoded : `./${encoded}`;
}

// The packages whose real implementations are part of the model rather than
// arbitrary package code. Everything else outside the project must fail closed.
const trustedRuntimeSpecifier = spec => spec === "effect" || spec.startsWith("effect/")
  || spec === "bignumber.js" || spec.startsWith("bignumber.js/");

// The names a top-level statement binds, so a run can keep only the ones its targets need.
function boundNames(statement) {
  const names = new Set();
  const bind = pattern => {
    if (ts.isIdentifier(pattern)) names.add(pattern.text);
    else if (ts.isBindingElement(pattern)) bind(pattern.name);
    else if (ts.isObjectBindingPattern(pattern) || ts.isArrayBindingPattern(pattern)) pattern.elements.forEach(bind);
  };
  if ((ts.isFunctionDeclaration(statement) || ts.isClassDeclaration(statement)) && statement.name) names.add(statement.name.text);
  // `export default function f` also binds the public name `default`.
  if (ts.getModifiers?.(statement)?.some(m => m.kind === ts.SyntaxKind.DefaultKeyword)) names.add("default");
  if (ts.isVariableStatement(statement)) statement.declarationList.declarations.forEach(d => bind(d.name));
  if (ts.isImportDeclaration(statement) && statement.importClause) {
    const clause = statement.importClause;
    if (clause.name) names.add(clause.name.text);
    if (clause.namedBindings && ts.isNamespaceImport(clause.namedBindings)) names.add(clause.namedBindings.name.text);
    else clause.namedBindings?.elements.forEach(e => names.add(e.name.text));
  }
  if (ts.isExportAssignment(statement)) names.add("default");
  // `export {x}`/`export {x as pub}` bind the public names; `export *` binds nothing
  // known; `export * as ns` binds the namespace.
  if (ts.isExportDeclaration(statement) && statement.exportClause) {
    if (ts.isNamedExports(statement.exportClause)) for (const el of statement.exportClause.elements) names.add(el.name.text);
    else if (ts.isNamespaceExport(statement.exportClause)) names.add(statement.exportClause.name.text);
  }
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
  if ((ts.isFunctionDeclaration(root) || ts.isFunctionExpression(root)) && root.name) bound.add(root.name.text);
  // `var` is the one declaration whose scope is the enclosing function, however
  // deep its block: a declaration list is `var` unless flagged `let`/`const`/`using`.
  const isVar = declaration =>
    ts.isVariableDeclarationList(declaration.parent)
      && !(declaration.parent.flags & (ts.NodeFlags.Let | ts.NodeFlags.Const | ts.NodeFlags.Using));
  const walk = (node, sameBlock) => {
    if (node !== root && ts.isFunctionLike(node)) {
      // A function declared directly in this scope binds its name here; in a
      // nested block it is confined there. Its body never hoists outward.
      if (sameBlock && ts.isFunctionDeclaration(node) && node.name) bound.add(node.name.text);
      return;
    }
    if (ts.isClassDeclaration(node) && node !== root && node.name && sameBlock) bound.add(node.name.text);
    if (ts.isVariableDeclaration(node) && (sameBlock || isVar(node))) bind(node.name);
    if (sameBlock && ts.isParameter(node)) bind(node.name);
    if (sameBlock && ts.isCatchClause(node) && node.variableDeclaration) bind(node.variableDeclaration.name);
    if (sameBlock && ts.isBindingElement(node)) bind(node.name);
    ts.forEachChild(node, child => {
      // A function or catch body block is that scope itself; any other scoped
      // construct confines its `let`/`const`/class/function bindings — only its
      // `var` declarations, collected above, reach the enclosing scope.
      const bodyBlock = ts.isBlock(child) && (ts.isFunctionLike(node) || ts.isCatchClause(node));
      walk(child, sameBlock && (!SCOPED(child) || bodyBlock));
    });
  };
  walk(root, true);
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

// `provided` names are supplied from outside the module's own statements (a
// re-export the run resolves and emits itself), so they are not undeclared.
function isolate(statements, wanted, provided = new Set()) {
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
        if (!GLOBALS.has(name) && !provided.has(name))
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
  // A side-effect import binds nothing, but real module loading still evaluates it.
  for (const [i, statement] of statements.entries()) {
    if (ts.isImportDeclaration(statement) && !statement.importClause) keep[i] = true;
  }
  return { keep, reason: null };
}

// The statement's text up to `from`, with its named clause pruned to the names
// `required` actually reads — or null when nothing changes. A clause the provider
// can't satisfy fails the whole module load, and the provider emits only what is
// needed, so an unused sibling binding must not survive in the clause.
function pruneClause(statement, required, parsed) {
  // [kept element texts, whether any element was dropped]
  const named = bindings => {
    const keptEls = bindings.elements.filter(el => required.has(el.name.text));
    return [keptEls.map(el => el.getText(parsed)), keptEls.length !== bindings.elements.length];
  };
  if (ts.isImportDeclaration(statement)) {
    const clause = statement.importClause;
    if (!clause || (clause.namedBindings && ts.isNamespaceImport(clause.namedBindings))) return null;
    const [els, dropped] = clause.namedBindings ? named(clause.namedBindings) : [[], false];
    const keepDefault = !!clause.name && required.has(clause.name.text);
    if (!dropped && keepDefault === !!clause.name) return null; // nothing changes
    const head = els.length ? `{ ${els.join(", ")} }` : "";
    const parts = [keepDefault ? clause.name.text : "", head].filter(x => x);
    if (!parts.length) return null; // never drops the whole binding
    return `import ${parts.join(", ")} from `;
  }
  if (ts.isExportDeclaration(statement) && statement.exportClause && ts.isNamedExports(statement.exportClause)) {
    const [els, dropped] = named(statement.exportClause);
    if (!dropped || !els.length) return null;
    return `export { ${els.join(", ")} } from `;
  }
  return null;
}

// Names a CommonJS module visibly exports, enough for re-export resolution. Node
// still decides what the real module object contains; this analysis never executes it.
function commonJsExportNames(text, file) {
  const names = new Set(["default"]);
  const source = ts.createSourceFile(file, text, ts.ScriptTarget.ES2022, true, ts.ScriptKind.JS);
  const moduleExports = node => ts.isPropertyAccessExpression(node)
    && ts.isIdentifier(node.expression) && node.expression.text === "module" && node.name.text === "exports";
  const member = node => {
    if (ts.isPropertyAccessExpression(node)) {
      if (ts.isIdentifier(node.expression) && node.expression.text === "exports") return node.name.text;
      if (moduleExports(node.expression)) return node.name.text;
    }
    if (ts.isElementAccessExpression(node) && ts.isStringLiteral(node.argumentExpression)) {
      if (ts.isIdentifier(node.expression) && node.expression.text === "exports") return node.argumentExpression.text;
      if (moduleExports(node.expression)) return node.argumentExpression.text;
    }
    return undefined;
  };
  const objectNames = object => {
    for (const property of object.properties) {
      if (ts.isPropertyAssignment(property) || ts.isShorthandPropertyAssignment(property)) {
        if (ts.isIdentifier(property.name) || ts.isStringLiteral(property.name)) names.add(property.name.text);
      }
    }
  };
  const visit = node => {
    if (ts.isBinaryExpression(node) && node.operatorToken.kind === ts.SyntaxKind.EqualsToken) {
      const exported = member(node.left);
      if (exported) names.add(exported);
      if (moduleExports(node.left) && ts.isObjectLiteralExpression(node.right)) objectNames(node.right);
    }
    ts.forEachChild(node, visit);
  };
  visit(source);
  return names;
}

// Copy the project-local CommonJS dependency closure without running it. A bare
// or dynamic `require` makes the runtime unavailable to this comparison: following
// it could execute arbitrary package code, which the comparison must not do.
function inspectCommonJs(abs, realRoot) {
  const files = new Map(), visiting = new Set();
  const visit = path => {
    const rel = relative(realRoot, path);
    if (packagePath(path)) return `${path} is package code, which this comparison must not execute`;
    if (!insideComparedProject(realRoot, path)) return `${path} is outside the compared project`;
    if (files.has(rel) || visiting.has(rel)) return null;
    visiting.add(rel);
    let problem = null, text;
    try { text = readFileSync(path, "utf8"); }
    catch (error) { problem = `${path} could not be read: ${error?.message ?? error}`; }
    if (!problem) {
      const entry = { abs: path, text, requires: [], exports: path.endsWith(".json") ? new Set(["default"]) : commonJsExportNames(text, path) };
      files.set(rel, entry);
      if (!path.endsWith(".json")) {
        const scanned = staticRequireCalls(text, path);
        if (scanned.problem) {
          problem = `${path} ${scanned.problem === "indirect require" ? "uses require indirectly" : `has a ${scanned.problem}`}, so its runtime dependencies cannot be isolated`;
        } else {
          for (const call of scanned.calls) {
            const spec = call.spec;
            if (!spec.startsWith(".")) {
              problem = `${path} requires ${JSON.stringify(spec)}, which is outside the compared project`;
              break;
            }
            const resolution = resolveLiteralRequire(spec, path);
            if (!resolution.path) {
              problem = `${path} requires ${JSON.stringify(spec)}, which cannot be resolved: ${resolution.error?.message ?? resolution.error}`;
              break;
            }
            const dependency = resolution.path;
            if (packagePath(dependency)) {
              problem = `${path} requires ${JSON.stringify(spec)}, which is outside the compared project`;
              break;
            }
            if (!dependency.endsWith(".json") && !commonJsFile(dependency)) {
              problem = `${path} requires ${JSON.stringify(spec)}, which is not CommonJS`;
              break;
            }
            const dependencyRel = relative(realRoot, dependency);
            entry.requires.push({ ...call, dependency: dependencyRel });
            problem = visit(dependency);
            if (problem) break;
          }
        }
      }
    }
    visiting.delete(rel);
    return problem;
  };
  const problem = visit(abs);
  if (!problem) {
    // A copied file cannot depend on the checkout's package.json `main`,
    // directory layout, or symlinks still being present in the output. Point
    // every static require at the exact copied file Node resolved there.
    for (const entry of files.values()) {
      for (const call of [...entry.requires].sort((a, b) => b.start - a.start)) {
        entry.text = `${entry.text.slice(0, call.start)}${JSON.stringify(copiedRequireSpecifier(relative(realRoot, entry.abs), call.dependency))}${entry.text.slice(call.end)}`;
      }
    }
  }
  return { files, problem };
}

// Files reached by a target run for real. Anything else they import is replaced,
// so the comparison runs only code that was translated, and doesn't depend on
// packages being installed.
// `expose` maps a file to names emitted only when the file itself declares them
// (a `service:` tag class kept private): each joins the file's needs, and a
// private one goes out as `__proofci_<name>` like a private target.
export function compile(root, files, imports, out, effects = [], needs = {}, expose = {}) {
  const realRoot = realpathSync(root);
  // An outside call is replaced by a stand-in that asks the test's world, wherever it is declared.
  const byName = new Map(effects.map(e => [e.call.split("::").at(-1), e]));
  const asksWorld = (name, e) => `export function ${name}(...args) { return globalThis.__proofciWorld(${JSON.stringify(e.id)}, args); }\n`;

  // TypeScript resolution can end at a declaration file while Node would load
  // the runtime file beside it. Follow that runtime file only inside the
  // compared project. A package implementation is deliberately not executable
  // here; neither is a missing one. In both cases a kept use is a hard
  // comparison limitation, never a stub that can prove agreement.
  const declarationRuntimes = new Map();  // declaration absolute path -> runtime absolute path
  const unavailableDeclarations = new Map(); // declaration absolute path -> why not runnable
  const runtimeFiles = new Set();            // runtime files, relative to realRoot
  const copied = new Map();                  // CommonJS/JSON relative file -> { abs, text, exports }
  const canonical = path => existsSync(path) ? realpathSync(path) : path;
  const inputPath = file => canonical(resolve(join(root, file)));
  const importPath = (file, path) => canonical(isAbsolute(path) ? path : resolve(dirname(join(root, file)), path));
  const displayPath = abs => {
    const rel = relative(realRoot, abs);
    return rel === ".." || rel.startsWith("../") || isAbsolute(rel) ? abs : rel;
  };
  const declarationReason = abs => `the declaration file ${displayPath(abs)} has no runnable implementation inside the compared project`;
  const runtimeImportSpecs = new Map(); // ESM runtime relative file -> specifier -> absolute resolution
  const copyInspected = inspected => {
    for (const [file, entry] of inspected.files) {
      copied.set(file, entry);
      runtimeFiles.add(file);
    }
  };
  // Follow the literal project-local static closure of an ESM runtime file. It
  // is emitted and rewritten like compared project code. A bare import is not
  // real project code it can run, so except for the trusted model libraries it
  // makes this implementation unavailable rather than becoming a fabricated stub.
  const inspectEsm = implementation => {
    const visited = new Set(), visiting = new Set();
    const visit = path => {
      const rel = relative(realRoot, path);
      if (packagePath(path)) return `${path} is package code, which this comparison must not execute`;
      if (!insideComparedProject(realRoot, path)) return `${path} is outside the compared project`;
      if (visited.has(rel) || visiting.has(rel)) return null;
      visiting.add(rel);
      let problem = null, text;
      try { text = readFileSync(path, "utf8"); }
      catch (error) { problem = `${path} could not be read: ${error?.message ?? error}`; }
      if (!problem && (commonJsFile(path) || path.endsWith(".json"))) {
        const inspected = inspectCommonJs(path, realRoot);
        if (inspected.problem) problem = inspected.problem;
        else copyInspected(inspected);
      } else if (!problem) {
        runtimeFiles.add(rel);
        const source = ts.createSourceFile(path, text, ts.ScriptTarget.ES2022, true, ts.ScriptKind.JS);
        const scan = node => {
          if (problem) return;
          if (ts.isCallExpression(node) && node.expression.kind === ts.SyntaxKind.ImportKeyword)
            problem = `${path} has a dynamic import, so its runtime dependencies cannot be isolated`;
          ts.forEachChild(node, scan);
        };
        scan(source);
        const specs = new Map();
        runtimeImportSpecs.set(rel, specs);
        for (const statement of source.statements) {
          if (problem) break;
          const spec = statement.moduleSpecifier?.text;
          if (!spec) continue;
          const attributes = statement.attributes ?? statement.assertClause;
          if (attributes?.elements?.length) {
            problem = `${path} imports ${JSON.stringify(spec)} with import attributes, which this comparison cannot isolate`;
            break;
          }
          if (!localEsmSpecifier(spec)) {
            if (trustedRuntimeSpecifier(spec)) continue;
            problem = `${path} imports ${JSON.stringify(spec)}, which is outside the compared project`;
            break;
          }
          const resolution = resolveLiteralEsm(spec, path);
          if (!resolution.path) {
            problem = `${path} imports ${JSON.stringify(spec)}, which cannot be resolved: ${resolution.error?.message ?? resolution.error}`;
            break;
          }
          const dependency = resolution.path;
          specs.set(spec, dependency);
          problem = visit(dependency);
        }
      }
      visiting.delete(rel);
      visited.add(rel);
      return problem;
    };
    return visit(implementation);
  };
  // Null means usable; a string is the precise reason it cannot be isolated.
  const runtimeProblem = implementation => {
    if (packagePath(implementation)) return `${displayPath(implementation)} is package code, which this comparison must not execute`;
    const beforeFiles = new Set(runtimeFiles), beforeCopied = new Map(copied), beforeSpecs = new Map(runtimeImportSpecs);
    const problem = commonJsFile(implementation)
      ? (() => {
          const inspected = inspectCommonJs(implementation, realRoot);
          if (!inspected.problem) copyInspected(inspected);
          return inspected.problem;
        })()
      : inspectEsm(implementation);
    if (problem) {
      runtimeFiles.clear(); beforeFiles.forEach(file => runtimeFiles.add(file));
      copied.clear(); beforeCopied.forEach((entry, file) => copied.set(file, entry));
      runtimeImportSpecs.clear(); beforeSpecs.forEach((specs, file) => runtimeImportSpecs.set(file, specs));
    }
    return problem;
  };
  const inspectDeclaration = abs => {
    if (declarationRuntimes.has(abs) || unavailableDeclarations.has(abs) || !ts.isDeclarationFileName(abs)) return;
    const implementation = declarationImplementation(abs);
    const problem = implementation ? runtimeProblem(implementation) : declarationReason(abs);
    if (!problem) declarationRuntimes.set(abs, implementation);
    else unavailableDeclarations.set(abs, implementation ? `${declarationReason(abs)} (${problem})` : problem);
  };
  for (const file of new Set([...files, ...Object.keys(needs), ...Object.keys(expose)])) {
    if (ts.isDeclarationFileName(file) && existsSync(join(root, file))) inspectDeclaration(inputPath(file));
  }
  for (const [file, map] of Object.entries(imports)) {
    for (const resolved of Object.values(map ?? {})) {
      if (typeof resolved !== "string") continue;
      const abs = importPath(file, resolved);
      if (ts.isDeclarationFileName(abs)) inspectDeclaration(abs);
    }
  }

  const reasons = {};
  // A direct need on a declaration is a need on the runtime file it describes.
  // Without that file the need itself is impossible to satisfy; it must not be
  // parsed as TypeScript (declaration files are not runnable compilation inputs).
  const redirectedNeeds = {};
  for (const [file, names] of Object.entries(needs)) {
    if (!ts.isDeclarationFileName(file)) {
      redirectedNeeds[file] = [...names];
      continue;
    }
    const abs = inputPath(file);
    const implementation = declarationRuntimes.get(abs);
    if (!implementation) {
      reasons[file] = unavailableDeclarations.get(abs) ?? declarationReason(abs);
      continue;
    }
    const runtime = relative(realRoot, implementation);
    redirectedNeeds[runtime] = [...new Set([...(redirectedNeeds[runtime] ?? []), ...names])];
  }

  const runnableFiles = [...new Set([...files
    .filter(file => !ts.isDeclarationFileName(file) && existsSync(join(root, file))), ...runtimeFiles])];
  const reached = new Set(runnableFiles);
  // A package's index can re-export a value from a file the translation reached. Such a name
  // is real, so it comes from that file, and only the rest are stubbed.
  const exported = new Map();
  for (const file of runnableFiles) {
    const source = ts.createSourceFile(file, readFileSync(join(root, file), "utf8"), ts.ScriptTarget.ES2022, true);
    for (const statement of source.statements) {
      if (!ts.getModifiers?.(statement)?.some(m => m.kind === ts.SyntaxKind.ExportKeyword)) continue;
      if (ts.isVariableStatement(statement)) {
        for (const d of statement.declarationList.declarations) if (ts.isIdentifier(d.name)) exported.set(d.name.text, file);
      } else if (ts.isFunctionDeclaration(statement) && statement.name) exported.set(statement.name.text, file);
    }
  }
  const transpiled = new Map();
  const parsedOf = file => {
    if (!transpiled.has(file)) {
      // The real file name decides the parse mode: without it every file is a
      // `.ts` nameless input parsed with the `jsx` option as TSX, and a generic
      // arrow like `<T>(xs: T[]) => ...` misreads as a React element.
      let js = ts.transpileModule(readFileSync(join(root, file), "utf8"), {
        compilerOptions: { target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ESNext, jsx: ts.JsxEmit.React, removeComments: true },
        fileName: file,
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
      transpiled.set(file, schemaHooks(js));
    }
    return ts.createSourceFile("out.mjs", transpiled.get(file), ts.ScriptTarget.ES2022, true);
  };
  // Seed each file's set from its own targets, then grow it by what kept statements in other
  // files import from this one: a helper imported by a target elsewhere must not be dropped.
  const wanted = new Map(Object.entries(redirectedNeeds).map(([f, names]) => [f, new Set(names)]));
  for (const [file, names] of Object.entries(expose)) {
    if (!reached.has(file) || !existsSync(join(root, file))) continue;
    const declared = new Set([...parsedOf(file).statements]
      .filter(s => !ts.isImportDeclaration(s) && !ts.isExportDeclaration(s) && !ts.isImportEqualsDeclaration(s))
      .flatMap(s => [...boundNames(s)]));
    for (const name of names) {
      if (!declared.has(name)) continue;
      if (!wanted.has(file)) wanted.set(file, new Set());
      wanted.get(file).add(name);
    }
  }
  const importNeeds = (statement, required) => {
    // The names a kept `import`/`export ... from` reads from its resolved module — only the
    // ones actually required here, so an unused sibling binding can't pull a crashing
    // initializer back into the exporting module.
    const pairs = []; // [local/public name, source-module name]
    if (ts.isImportDeclaration(statement)) {
      const clause = statement.importClause;
      // A side-effect import reads no exported name, but it still loads the module.
      if (!clause) return { all: true };
      if (clause.namedBindings && ts.isNamespaceImport(clause.namedBindings)) return { all: true };
      if (clause.name) pairs.push([clause.name.text, "default"]);
      clause.namedBindings?.elements.forEach(el => pairs.push([el.name.text, (el.propertyName ?? el.name).text]));
    } else {
      // `export {x} from`/`export {x as pub} from`: the public name is read here, the source
      // name (propertyName when present) is what the other module declares.
      if (!statement.exportClause) return { all: true }; // export *
      // `export * as ns` reads the whole module as a namespace, like a namespace import.
      if (ts.isNamespaceExport(statement.exportClause))
        return required.has(statement.exportClause.name.text) ? { all: true } : { names: [], all: false };
      statement.exportClause.elements.forEach(el => pairs.push([el.name.text, (el.propertyName ?? el.name).text]));
    }
    return { names: pairs.filter(([local]) => required.has(local)).map(([, remote]) => remote), all: false };
  };
  // What a file's import/export specifier resolves to. A declaration resolution
  // is followed to the project-local runtime file it describes when one is
  // available; otherwise it is remembered as unavailable rather than silently
  // becoming a stand-in.
  const resolutionOf = (file, spec) => {
    const raw = runtimeImportSpecs.get(file)?.get(spec) ?? imports[file]?.[spec];
    if (!raw) return null;
    const abs = importPath(file, raw);
    if (ts.isDeclarationFileName(abs)) {
      const implementation = declarationRuntimes.get(abs);
      return {
        declaration: abs,
        unavailable: implementation ? null : unavailableDeclarations.get(abs) ?? declarationReason(abs),
        target: implementation ? relative(realRoot, implementation) : null,
        resolved: implementation ?? abs,
      };
    }
    return { target: relative(realRoot, abs), resolved: abs };
  };
  // The reached module a file's import/export specifier resolves to, or null.
  const resolvedModule = (file, spec) => {
    const resolution = resolutionOf(file, spec);
    return resolution?.target && reached.has(resolution.target) ? resolution.target : null;
  };
  // `name` is bound by the file's own statements — a declaration or an import —
  // not only passed through a re-export.
  const locallyBound = (file, name) =>
    copied.has(file) ? copied.get(file).exports.has(name)
    : [...parsedOf(file).statements].some(s =>
      boundNames(s).has(name) && !(ts.isExportDeclaration(s) && s.moduleSpecifier)
      // A private declaration does not satisfy the public name: `export *` still
      // re-exports the provider's binding of the same name over it.
      && (ts.isExportDeclaration(s) || ts.isExportAssignment(s)
          || ts.getModifiers?.(s)?.some(m => m.kind === ts.SyntaxKind.ExportKeyword)));
  // The [file, name] ultimately providing a name a module only re-exports
  // (`export {x as n} from` or `export *` chains), or null when the chain leaves
  // the reached files or can't be followed. The run then emits the re-export
  // itself, pointed at the provider, and only what the name needs ever loads:
  // a barrel's other re-exports (an Effect `Schema` module that crashes at
  // load) are never in the graph.
  const chaseReexport = (file, name, seen = new Set()) => {
    if (seen.has(file)) return null;
    seen.add(file);
    if (locallyBound(file, name)) return [file, name];
    const stars = [];
    for (const s of parsedOf(file).statements) {
      if (!ts.isExportDeclaration(s) || !s.moduleSpecifier) continue;
      const target = resolvedModule(file, s.moduleSpecifier.text);
      if (!target) continue;
      if (!s.exportClause) { stars.push(target); continue; }
      // `export * as ns` is opaque here: the namespace object can't be chased to
      // one provider name. It is bound locally, so the chase never looks for it.
      if (!ts.isNamedExports(s.exportClause)) continue;
      for (const el of s.exportClause.elements) {
        if (el.name.text !== name) continue;
        const hit = chaseReexport(target, (el.propertyName ?? el.name).text, seen);
        if (hit) return hit;
      }
    }
    for (const target of stars) {
      const hit = chaseReexport(target, name, seen);
      if (hit) return hit;
    }
    return null;
  };
  // Every public name a module exports, following `export *` chains into reached
  // files: a namespace import can read any of them, so all of them propagate.
  const publicExports = (file, seen = new Set()) => {
    if (seen.has(file)) return new Set();
    seen.add(file);
    if (copied.has(file)) return new Set(copied.get(file).exports);
    const out = new Set();
    for (const s of parsedOf(file).statements) {
      if (ts.isExportDeclaration(s)) {
        // `export {x}`/`export {x as y}` (from here or elsewhere) names the public names;
        // `export * as ns` names the namespace; `export *` hands on whatever the target has.
        if (s.exportClause && ts.isNamedExports(s.exportClause)) s.exportClause.elements.forEach(el => out.add(el.name.text));
        else if (s.exportClause && ts.isNamespaceExport(s.exportClause)) out.add(s.exportClause.name.text);
        else if (!s.exportClause && s.moduleSpecifier) {
          const t = resolvedModule(file, s.moduleSpecifier.text);
          // `export *` never re-exports the provider's default.
          if (t) for (const n of publicExports(t, seen)) if (n !== "default") out.add(n);
        }
      } else if (ts.isExportAssignment(s)) {
        out.add("default");
      } else if (ts.getModifiers?.(s)?.some(m => m.kind === ts.SyntaxKind.ExportKeyword)) {
        // `export default function f` exports `default` — its local name is not visible.
        if (ts.getModifiers?.(s)?.some(m => m.kind === ts.SyntaxKind.DefaultKeyword)) out.add("default");
        else for (const n of boundNames(s)) out.add(n);
      }
    }
    return out;
  };
  // file -> { public name: [provider file, provider name] } for names the file
  // re-exports without declaring; emitted as an explicit re-export per name.
  const runtimeReasonFiles = new Set();
  const moduleEdges = new Map(); // importer -> internal modules its kept statements load
  const addEdge = (importer, dependency) => {
    if (!moduleEdges.has(importer)) moduleEdges.set(importer, new Set());
    moduleEdges.get(importer).add(dependency);
  };
  const reexports = {};
  for (let grew = true; grew;) {
    grew = false;
    for (const [file, want] of wanted) {
      if (reasons[file] || copied.has(file) || ts.isDeclarationFileName(file)) continue;
      for (const name of want) {
        // A name an import, export or exported declaration binds is already
        // followed through the kept statements. A private declaration binds the
        // name only inside the module — `export *` still re-exports the
        // provider's public binding over it — so that name needs the chase.
        const bound = [...parsedOf(file).statements].some(s => boundNames(s).has(name)
          && (ts.isImportDeclaration(s) || ts.isExportDeclaration(s) || ts.isExportAssignment(s)
              || ts.getModifiers?.(s)?.some(m => m.kind === ts.SyntaxKind.ExportKeyword)));
        if (bound || Object.hasOwn(reexports[file] ?? {}, name)) continue;
        const hit = chaseReexport(file, name);
        if (!hit) {
          // `export *` binds no names statically, so a declaration-only target
          // would otherwise surface as "not declared" — or as a missing module
          // — rather than the real comparison limitation.
          const unavailable = [...parsedOf(file).statements].find(s =>
            ts.isExportDeclaration(s) && !s.exportClause && s.moduleSpecifier
            && resolutionOf(file, s.moduleSpecifier.text)?.unavailable);
          if (unavailable) {
            const spec = unavailable.moduleSpecifier.text;
            reasons[file] = `the re-export of \`${spec}\` is a runtime dependency, but ${resolutionOf(file, spec).unavailable}`;
            runtimeReasonFiles.add(file);
          }
          continue; // otherwise nothing provides it — isolate below says so
        }
        (reexports[file] ??= {})[name] = hit;
        if (!wanted.has(hit[0])) wanted.set(hit[0], new Set());
        if (!wanted.get(hit[0]).has(hit[1])) { wanted.get(hit[0]).add(hit[1]); grew = true; }
      }
      if (reasons[file]) continue;
      const parsed = parsedOf(file);
      const { keep, reason } = isolate([...parsed.statements], [...want], new Set(Object.keys(reexports[file] ?? {})));
      if (reason) { reasons[file] = reason; continue; }
      // Names this file requires: its wanted set plus whatever kept statements read.
      const required = new Set(want);
      parsed.statements.forEach((s, i) => {
        if (keep[i]) dependencies(s).needs.forEach(n => required.add(n));
      });
      for (const [i, statement] of parsed.statements.entries()) {
        if (!keep[i] || !statement.moduleSpecifier) continue;
        const target = resolvedModule(file, statement.moduleSpecifier.text);
        if (!target) continue;
        if (!wanted.has(target)) wanted.set(target, new Set());
        const { names, all } = importNeeds(statement, required);
        const add = all ? [...publicExports(target)] : names;
        for (const n of add) if (!wanted.get(target).has(n)) { wanted.get(target).add(n); grew = true; }
      }
    }
  }
  const outputModule = file => copied.has(file) ? copiedModule_(file) : module_(file);
  for (const file of runnableFiles) {
    if (copied.has(file)) {
      const copiedPath = join(out, copiedModule_(file));
      mkdirSync(dirname(copiedPath), { recursive: true });
      writeFileSync(copiedPath, copied.get(file).text);
      // A copied `.js` must stay CommonJS even when its source scope depended
      // on a package.json the output layout does not reproduce. A copied
      // package.json is real data (and may itself carry that type), never a
      // file this marker may overwrite.
      if (file.endsWith(".js")) {
        const manifest = posix.join(dirname(copiedModule_(file)), "package.json");
        if (!copied.has(manifest))
          writeFileSync(join(out, manifest), `{ "type": "commonjs" }\n`);
      }
      if (wanted.has(file)) {
        // A direct target in a CommonJS runtime needs an ESM entry point. The
        // facade reads the copied module object; it does not fabricate any export.
        const local = "__proofci_cjs_module";
        const rel = emittedEsmSpecifier(posix.relative(dirname(module_(file)), copiedModule_(file)));
        const reserved = new Set(["await", "break", "case", "catch", "class", "const", "continue", "debugger", "default", "delete", "do", "else", "enum", "export", "extends", "false", "finally", "for", "function", "if", "import", "in", "instanceof", "new", "null", "return", "super", "switch", "this", "throw", "true", "try", "typeof", "var", "void", "while", "with", "yield"]);
        const names = [...wanted.get(file)].filter(name => /^[A-Za-z_$][\w$]*$/.test(name) && !reserved.has(name));
        const facade = `import ${local} from ${JSON.stringify(rel)};\nexport default ${local};\n`
          + names.map(name => `export const ${name} = ${local}[${JSON.stringify(name)}];\n`).join("");
        const facadePath = join(out, module_(file));
        mkdirSync(dirname(facadePath), { recursive: true });
        writeFileSync(facadePath, facade);
      }
      continue;
    }
    let parsed = parsedOf(file);
    let js = transpiled.get(file);
    // Emit only what this file's targets reach: a construct they don't need (a class the
    // runtime can't evaluate, one-off setup code) can't crash the run.
    const wantedNames = [...(wanted.get(file) ?? [])];
    let required = new Set(wantedNames);
    // A file in the wanted map is pruned even when the set is empty: a namespace
    // import of a barrel whose chain yields no public names must not emit the
    // barrel — and with it every provider it star-re-exports — unpruned.
    if (wanted.has(file)) {
      if (runtimeReasonFiles.has(file)) continue;
      const { keep, reason } = isolate([...parsed.statements], wantedNames, new Set(Object.keys(reexports[file] ?? {})));
      if (reason) { reasons[file] = reason; continue; }
      let unavailable = null;
      for (const [i, statement] of parsed.statements.entries()) {
        if (!keep[i] || !statement.moduleSpecifier) continue;
        const spec = statement.moduleSpecifier.text;
        const resolution = resolutionOf(file, spec);
        const trusted = trustedRuntimeSpecifier(spec);
        if (resolution?.unavailable && !trusted) {
          unavailable = `the import of \`${spec}\` is a runtime dependency, but ${resolution.unavailable}`;
          break;
        }
        const dependency = resolvedModule(file, spec);
        if (dependency) addEdge(file, dependency);
      }
      if (unavailable) {
        reasons[file] = unavailable;
        runtimeReasonFiles.add(file);
        continue;
      }
      const kept = new Set();
      parsed.statements.forEach((s, i) => { if (keep[i]) boundNames(s).forEach(n => kept.add(n)); });
      const needed = new Set(wantedNames);
      // An export that names a dropped binding makes the module fail to load, so only exports
      // of kept names stay; `export *` hides its names and never stays.
      const exportNeeded = s => {
        if (ts.isExportAssignment(s)) return needed.has("default");
        if (!ts.isExportDeclaration(s) || !s.exportClause) return false;
        if (ts.isNamespaceExport(s.exportClause)) return needed.has(s.exportClause.name.text);
        if (!ts.isNamedExports(s.exportClause)) return false;
        return s.exportClause.elements.some(el => s.moduleSpecifier ? needed.has(el.name.text) : kept.has((el.propertyName ?? el.name).text));
      };
      js = [...parsed.statements].filter((s, i) => keep[i] || exportNeeded(s)).map(s => s.getText(parsed)).join("\n");
      // The names kept code actually reads: an import/re-export clause is pruned
      // to them, because the provider emits only what they need — a sibling name
      // the clause still asked for would fail the module load.
      parsed.statements.forEach((st, i) => {
        if (keep[i]) dependencies(st).needs.forEach(n => required.add(n));
      });
      parsed = ts.createSourceFile("out.mjs", js, ts.ScriptTarget.ES2022, true);
      // A wanted name the file does not export (a private helper the comparison
      // needs) still has to be loadable: expose it.
      const exposed = new Set(), aliases = new Set();
      for (const s of parsed.statements) {
        const mods = ts.getModifiers?.(s) ?? [];
        // `export default function f` exports `default`, not `f`: its local name
        // still needs the appended export below.
        if (mods.some(m => m.kind === ts.SyntaxKind.DefaultKeyword)) exposed.add("default");
        else if (mods.some(m => m.kind === ts.SyntaxKind.ExportKeyword))
          boundNames(s).forEach(n => exposed.add(n));
        if (ts.isExportDeclaration(s) && s.exportClause && ts.isNamedExports(s.exportClause))
          for (const el of s.exportClause.elements) {
            exposed.add(el.name.text);
            // `export { other as n }` exposes the name n but binds a different local.
            if ((el.propertyName ?? el.name).text !== el.name.text) aliases.add(el.name.text);
          }
        if (ts.isExportDeclaration(s) && s.exportClause && ts.isNamespaceExport(s.exportClause))
          exposed.add(s.exportClause.name.text);
        if (ts.isExportAssignment(s)) exposed.add("default");
      }
      // Only a locally bound name can be appended: one the file re-exports gets its
      // own `export { n } from <provider>` line below, and writing `export { n }`
      // for it too is a duplicate export. The appended export goes out under a
      // `__proofci_` name so an export alias can never point the lookup at a
      // different local — and a name like `then` can't make the module a thenable.
      // `local` is names with a real binding in the file: an export clause binds a
      // public name, not a local one.
      const local = new Set(parsed.statements.filter(s => !ts.isExportDeclaration(s))
        .flatMap(s => [...boundNames(s)]));
      const missing = wantedNames.filter(n => local.has(n)
        && !Object.hasOwn(reexports[file] ?? {}, n)
        && (!exposed.has(n) || aliases.has(n)));
      if (missing.length)
        js += `\nexport { ${missing.map(n => `${n} as __proofci_${n}`).join(", ")} };\n`;
    }
    const path = join(out, module_(file));
    mkdirSync(dirname(path), { recursive: true });
    let rewritten = js;
    const statements = parsed.statements.filter(s => s.moduleSpecifier).reverse();
    for (const statement of statements) {
      const specifier = statement.moduleSpecifier;
      const resolution = resolutionOf(file, specifier.text);
      const resolved = resolution?.resolved;
      const target = resolution?.target;
      let replacement;
      // The `effect` package is part of the model: its producers and combinators are the
      // semantics under test, so its imports stay real rather than becoming stand-ins.
      // `bignumber.js` too: it is the decimal oracle the model was written against.
      const effectSpec = trustedRuntimeSpecifier(specifier.text);
      if (target && reached.has(target)) {
        replacement = emittedEsmSpecifier(posix.relative(dirname(module_(file)), outputModule(target)));
      } else if (effectSpec) {
        try {
          replacement = pathToFileURL(createRequire(join(realRoot, "package.json")).resolve(specifier.text)).href;
        } catch {
          // The package isn't installed here (a failed vendored install on the
          // base): stand in like any other unresolvable import, so package-free
          // comparisons still run and the effect entry lands on not-compared.
          replacement = null;
        }
      } else { /* fall through to the stand-in below */ }
      // A verified remeda helper is part of the model: transpile it and its
      // verified imports so Node runs the real dispatch, not a stand-in. A
      // look-alike gets no dispatch semantics (the translator refuses it).
      if (!replacement && target && PURRY_FILE.test(target) && remedaHelperFile(resolved).trusted) {
        for (const helper of remedaHelperFiles(resolved)) {
          const rel = relative(realRoot, helper);
          const path = join(out, module_(rel));
          mkdirSync(dirname(path), { recursive: true });
          writeFileSync(path, ts.transpileModule(readFileSync(helper, "utf8"), {
            compilerOptions: { module: ts.ModuleKind.ES2022, target: ts.ScriptTarget.ES2022 },
            fileName: helper,
          }).outputText.replace(
            /(from\s+["']|import\s*\(\s*["'])(\.{1,2}\/[^"']+?)(["'])/g,
            (m, a, spec, q) => a + (spec.endsWith(".mjs") || /\.[cm]?[jt]sx?$/.test(spec) ? spec : `${spec}.mjs`) + q));
        }
        replacement = emittedEsmSpecifier(posix.relative(dirname(module_(file)), outputModule(target)));
      }
      if (!replacement) {
        const body = STAND_IN + importedNames(statement).map(n => byName.has(n)
          ? asksWorld(n, byName.get(n))
          : exported.has(n)
          ? `export { ${n} } from ${JSON.stringify(emittedEsmSpecifier(module_(exported.get(n))))};\n`
          : `export { stub as ${n} };\n`).join("");
        // A stand-in's number is arbitrary, but emission order depends on the
        // module walk. Name it from the exact importer/specifier/body instead:
        // comment-only or order-only differences then keep byte-identical
        // emitted modules, which is what the existing equality proof uses.
        // The full SHA-256 integer keeps the historical numeric shape while
        // making accidental or chosen collisions infeasible.
        const key = JSON.stringify([file, specifier.text, body]);
        const number = BigInt(`0x${createHash("sha256").update(key).digest("hex")}`).toString(10);
        const stub = `__stand_in_${number}.mjs`;
        writeFileSync(join(out, stub), body);
        replacement = emittedEsmSpecifier(posix.relative(dirname(module_(file)), stub));
      }
      const quoted = JSON.stringify(replacement);
      const pruned = pruneClause(statement, required, parsed);
      if (pruned !== null) {
        rewritten = `${rewritten.slice(0, statement.getStart(parsed))}${pruned}${quoted};${rewritten.slice(statement.end)}`;
      } else {
        rewritten = `${rewritten.slice(0, specifier.getStart(parsed))}${quoted}${rewritten.slice(specifier.end)}`;
      }
    }
    // Names the file only re-exports: one explicit re-export per name, pointed
    // at the provider, so the rest of the chain never loads.
    for (const [name, [provider, providerName]] of Object.entries(reexports[file] ?? {})) {
      const rel = emittedEsmSpecifier(posix.relative(dirname(module_(file)), outputModule(provider)));
      const clause = providerName === name ? `{ ${name} }` : `{ ${providerName} as ${name} }`;
      rewritten += `\nexport ${clause} from ${JSON.stringify(rel)};`;
    }
    writeFileSync(path, rewritten);
  }
  // A module that loads a failed declaration-dependent module is itself not
  // comparable. Propagate only along kept import edges; unrelated files that
  // import the same failing module for a dropped sibling stay isolated.
  for (let grew = true; grew;) {
    grew = false;
    for (const [importer, dependencies] of moduleEdges) {
      if (runtimeReasonFiles.has(importer) || reasons[importer]) continue;
      const dependency = [...dependencies].find(dep => runtimeReasonFiles.has(dep));
      if (!dependency) continue;
      runtimeReasonFiles.add(importer);
      reasons[importer] = `${importer} depends on ${dependency}, where ${reasons[dependency]}`;
      grew = true;
    }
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
const rejectionError = answer => answer.reject instanceof Error
  ? makeError(answer.reject.name, answer.reject.message)
  : makeError(answer.kind, answer.reject);
const text = value => `([${Array.from({ length: value.length }, (_, i) => value.charCodeAt(i)).join(", ")}] : Js.Str)`;

// Answers from a database are often empty or missing in the way that matters: an empty string is falsy
// but present. Random values rarely reach that, so some strings in an answer are emptied.
function emptied(type, value, random) {
  switch (type.kind) {
    case "string": return random() < 0.25 ? "" : value;
    case "array": return value.map(item => emptied(type.item, item, random));
    case "tuple": return type.elements.map((element, index) => emptied(element, value[index], random));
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
// `effectModule` runs the returned value as an Effect program (`runPromiseExit`).
export async function runAsync(fn, inputs, effects, seed, strict = false, effectModule, services = [], script = null, schemas = null) {
  const random = chance(seed);
  const scripted = script ? decodeTrace(script) : null;
  let scriptedCall = 0;
  let traceMatches = true;
  // A handle is a stand-in object. A call on it, `h.method(...)`, is the outside call listed for its class
  // and that method, and it is answered like any other. Reading anything else from it gives `undefined`.
  const made = new Map();
  const trace = [];
  const proxify = x => {
    if (Array.isArray(x)) return x.map(proxify);
    if (x instanceof Map) return new Map([...x].map(([k, v]) => [k, proxify(v)]));
    if (x instanceof Set) return new Set([...x].map(proxify));
    if (x === null || typeof x !== "object") return x;
    if (x instanceof Error) return makeError(x.name, x.message);
    // A real `BigNumber` input (materialized for a `decimal` parameter) keeps
    // its prototype — a plain copy would lose every method the call needs.
    if (x._isBigNumber === true) return x;
    // A materialized `Option` keeps its prototype (`Option.isSome` reads it).
    if (isEffectOption(x)) return x._tag === "Some" && effectModule ? effectModule.Option.some(proxify(x.value)) : x;
    if (x.__proofciHandle !== undefined) {
      if (!made.has(x.__proofciHandle)) {
        const target = { __proofciHandle: x.__proofciHandle, __class: x.__class };
        made.set(x.__proofciHandle, new Proxy(target, {
          get: (_, key) => {
            if (key in target) return target[key];
            const call = `${target.__class}#${key}`;
            const effect = typeof key === "string" && effects.find(e => e.call === call);
            // A service method returns an `Effect`: its call belongs to the trace when the
            // effect runs, not when the value is built — one kept for later, yielded twice
            // or never yielded records what actually happened.
            if (effect && effect.settled && effectModule)
              return (...args) => effectModule.Effect.suspend(() =>
                globalThis.__proofciWorld(effect.id, [made.get(target.__proofciHandle), ...args]));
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
  // A `service:` entry's stand-in: the object `provideService` hands to `yield* Tag`. Its
  // methods are the `Tag#method` effects, answered like any other outside call — but the
  // answer is an `Effect` (`succeed`/`fail`/`die`), not a resolved promise.
  const stubs = services.map(s => ({ ...s, stub: proxify({ __proofciHandle: s.handle, __class: s.tag }) }));
  globalThis.__proofciWorld = (id, args) => {
    const effect = effects.find(e => e.id === id);
    const settled = effect.settled && effectModule;
    let answer, turns = 0;
    if (scripted) {
      const recorded = scripted[scriptedCall++];
      const actualArgs = effect.params.map((type, i) => plainOptions(type, args[i]));
      const argsMatch = recorded && Array.isArray(recorded.args) && recorded.args.length === actualArgs.length
        && recorded.args.every((expected, index) => sameValue(expected, actualArgs[index]));
      if (!recorded || recorded.id !== id || !recorded.answer || !argsMatch) {
        traceMatches = false;
        answer = { reject: "the recorded effect trace does not match this call", kind: "Error" };
      } else {
        answer = recorded.answer;
        turns = recorded.turns;
        // Generated answers were proxified before the program saw them; decoded
        // handles need the same treatment or their methods are not effect calls.
        if (answer && "value" in answer) answer = { ...answer, value: proxify(answer.value) };
      }
    } else {
      if (random() < 0.2) {
        const message = MESSAGES[Math.floor(random() * MESSAGES.length)];
        const kind = ERRORS[Math.floor(random() * ERRORS.length)];
        answer = { reject: makeError(kind, message), kind };
      } else {
        answer = settled && effect.returns.errors?.length && random() < 0.3
          ? { failed: failureAnswer(effect.returns.errors, value, random) }
          : { value: proxify(emptied(settled ? effect.returns.value : effect.returns, value(settled ? effect.returns.value : effect.returns), random)) };
      }
      turns = Math.floor(random() * 3);
    }
    trace.push({ id, args: effect.params.map((type, i) => plainOptions(type, args[i])), answer, turns });
    const rejection = answer.reject !== undefined ? rejectionError(answer) : undefined;
    // The trace keeps the generated form; the program gets the real `Option` values.
    const answered = settled ? effect.returns.value : effect.returns;
    const lift = v => effectModule && describesOption(answered) ? materialize(null, answered, v, effectModule) : v;
    if (settled) {
      return rejection !== undefined ? effectModule.Effect.die(rejection)
        : answer.failed !== undefined ? effectModule.Effect.fail(answer.failed)
        : effectModule.Effect.succeed(lift(answer.value));
    }
    // A scripted synchronous throw happens before the operation can return a promise.
    // The call is still already in the history; `Effect.tryPromise` catches it like a rejection.
    if (rejection !== undefined && answer.sync === true) throw rejection;
    return new Promise((resolve, reject) => {
      const settle = () => (rejection !== undefined ? reject(rejection) : resolve(lift(answer.value)));
      if (turns === 0) queueMicrotask(settle); else setTimeout(settle, turns - 1);
    });
  };
  // `Schema.decodeUnknownEffect(S)` and its siblings, rewritten by `compile` to ask this
  // first: for a schema a `decode:`/`encode:` entry names, the decoder is the world's
  // answer, asked when the `Effect` runs (like a service method); any other schema decodes
  // for real.
  globalThis.__proofciSchemaCall = (member, real, schema, ...rest) => {
    const entry = effectModule && schemas?.get(schema)?.[SCHEMA_OPS[member]];
    if (!entry) return real(schema, ...rest);
    return input => effectModule.Effect.suspend(() => globalThis.__proofciWorld(entry.id, [input]));
  };
  let outcome;
  if (effectModule) {
    try {
      const v = fn(...proxify(inputs));
      // `provideService` only wraps an `Effect`: a Promise-returning target run with
      // services still present must settle as itself, not a defect both sides share.
      const provided = effectModule.Effect?.isEffect?.(v)
        ? stubs.reduce((e, s) => s.tagClass ? effectModule.Effect.provideService(e, s.tagClass, s.stub) : e, v)
        : v;
      outcome = effectModule.Effect?.isEffect?.(provided)
        ? { exit: await effectModule.Effect.runPromiseExit(provided) }
        : { value: await provided };
    } catch (error) {
      outcome = { error };
    }
  } else {
    try {
      outcome = { value: await fn(...proxify(inputs)) };
    } catch (error) {
      outcome = { error };
    }
  }
  delete globalThis.__proofciWorld;
  delete globalThis.__proofciSchemaCall;
  if (scripted && (scriptedCall !== scripted.length || !sameTrace(trace, scripted))) traceMatches = false;
  return { outcome, trace, traceMatches: scripted ? traceMatches : undefined };
}

// The `effect` package as the project under test resolves it (`Effect.runPromiseExit`,
// `Cause`). It is the comparison's oracle, so it must be the official 4.1.5 release:
// a tarball that only reports the version would prove its own semantics, not Effect's.
async function effectModule(root) {
  const req = createRequire(join(root, "package.json"));
  const dir = dirname(req.resolve("effect/package.json"));
  const bad = effectIntegrity(dir);
  if (bad) throw new Error(`the project's \`effect\` is an unrecognised \`effect\` package — \`${bad}\` does not match the official effect 4.1.5 release it must be`);
  return await import(pathToFileURL(req.resolve("effect")).href);
}

// The `bignumber.js` package as the project under test resolves it — the
// decimal oracle, pinned byte for byte like `effectModule`.
async function bignumberModule(root) {
  const req = createRequire(join(root, "package.json"));
  const dir = dirname(req.resolve("bignumber.js/package.json"));
  const bad = bignumberIntegrity(dir);
  if (bad) throw new Error(`the project's \`bignumber.js\` is an unrecognised \`bignumber.js\` package — \`${bad}\` does not match the official bignumber.js 11.1.5 release it must be`);
  return (await import(req.resolve("bignumber.js"))).default;
}

// The generated input with `decimal` slots (literal strings) materialized as
// the real installed `BigNumber`. It runs *after* `structuredClone`, which
// would strip `BigNumber`'s prototype.
function materialize(BN, type, v, effectNs = null) {
  // An `effect` `Option` is generated as `undefined`/value and handed to the program as
  // the real `Option.none()`/`Option.some(v)` of the pinned package.
  if (type?.kind === "optional" && type.effectOption && effectNs) {
    return v === undefined || v === null ? effectNs.Option.none() : effectNs.Option.some(materialize(BN, type.inner, v, effectNs));
  }
  if (v === null || v === undefined) return v;
  const materialize_ = (BN, type, v) => materialize(BN, type, v, effectNs);
  switch (type.kind) {
    case "decimal": return typeof v === "string" ? new BN(v) : v;
    case "array": return v.map(x => materialize_(BN, type.item, x));
    case "tuple": return type.elements.map((element, index) => materialize_(BN, element, v[index]));
    case "set": return new Set([...v].map(x => materialize_(BN, type.item, x)));
    case "map": return new Map([...v].map(([k, x]) => [k, materialize_(BN, type.value, x)]));
    case "dict": return Object.fromEntries(Object.entries(v).map(([k, x]) => [k, materialize_(BN, type.value, x)]));
    case "optional": return materialize_(BN, type.inner, v);
    case "record": {
      const out = { ...v };
      for (const f of type.fields) out[f.name] = materialize_(BN, f.type, out[f.name]);
      return out;
    }
    case "tagged": {
      const out = { ...v }, variant = type.variants.find(t => t.tag === v.kind);
      for (const f of variant?.fields ?? []) out[f.name] = materialize_(BN, f.type, out[f.name]);
      return out;
    }
    default: return v;
  }
}

// The pinned package's `Option` value (`Option.some`/`Option.none()`), told apart from a
// generated plain object by its prototype.
export function isEffectOption(v) {
  return v !== null && typeof v === "object" && Object.getPrototypeOf(v) !== Object.prototype
    && Object.getPrototypeOf(v) !== null && (v._tag === "None" || v._tag === "Some");
}

// A value with every `effect` `Option` its type describes read back as `undefined`/value,
// the form the generator makes and the trace records.
export function plainOptions(type, v) {
  if (!type) return v;
  switch (type.kind) {
    case "optional":
      if (type.effectOption && isEffectOption(v)) return v._tag === "None" ? undefined : plainOptions(type.inner, v.value);
      return v === null || v === undefined ? v : plainOptions(type.inner, v);
    case "array": return Array.isArray(v) ? v.map(x => plainOptions(type.item, x)) : v;
    case "tuple": return Array.isArray(v) ? type.elements.map((element, index) => plainOptions(element, v[index])) : v;
    case "record": {
      if (v === null || typeof v !== "object" || Object.getPrototypeOf(v) !== Object.prototype) return v;
      if (!type.fields.some(f => JSON.stringify(f.type).includes("\"effectOption\":true"))) return v;
      const out = { ...v };
      for (const f of type.fields) if (f.name in out) out[f.name] = plainOptions(f.type, out[f.name]);
      return out;
    }
    default: return v;
  }
}

const describesOption = type => JSON.stringify(type ?? null).includes("\"effectOption\":true");

// What Node's `Exit` means for the comparison: a `term` the model must produce, `defect`
// (the model must leave the model too), `undeclared` (a tagged failure the signature
// doesn't declare — always a disagreement), or `unmodelled` (an interrupt, or a value
// `term` can't write — counted and reported, never silently agreed).
export function expectedExit(effectNs, result, exit) {
  if (exit._tag === "Success") {
    const t = term(result.value, exit.value);

    return t === undefined ? "unmodelled" : `(Js.Settled.fulfilled ${t})`;
  }
  const found = effectNs.Cause.findErrorOption(exit.cause);
  if (found?._tag === "Some") {
    const error = found.value;
    const entry = (result.errors ?? []).find(e => e.tag === error?._tag);
    if (!entry) return "undeclared";
    const fields = entry.fields.map(f => term(f.type, error[f.name]));
    if (fields.includes(undefined)) return "unmodelled";
    const record = `(⟨${text(entry.tag)}${fields.length ? `, ${fields.join(", ")}` : ""}⟩ : _root_.${entry.lean})`;
    return `(Js.Settled.failed (Proofci.Effects.Failure.${entry.ctor} ${record}))`;
  }
  return effectNs.Cause.hasDies(exit.cause) ? "defect" : "unmodelled";
}

// The oracle that replays Node's answers, and the check that the model asked the same questions.
// A service method's failed answer: a declared `TaggedError` of its `E`, as the plain
// `{_tag, field: value, …}` object `Effect.fail` carries — `Exit.fail` and the model's
// `Js.Settled.failed` compare on `_tag` and fields, so it needn't be the class.
function failureAnswer(errors, value, random) {
  const entry = errors[Math.floor(random() * errors.length)];
  return { _tag: entry.tag, ctor: entry.ctor, lean: entry.lean,
    ...Object.fromEntries(entry.fields.map(f => [f.name, value(f.type)])) };
}

function replay(trace, effects, singleOp) {
  const op = id => `Proofci.Effects.Op.${effects.find(e => e.id === id).lean}`;
  const answer = (effect, a) => {
    if (a.reject !== undefined) {
      const rejection = rejectionError(a);
      return `Js.Answer.reject ⟨${text(rejection.name)}, ${text(rejection.message)}⟩`;
    }
    if (effect.settled) {
      if (a.failed !== undefined) {
        const fields = effect.returns.errors.find(e => e.tag === a.failed._tag)?.fields ?? [];
        const terms = fields.map(f => term(f.type, a.failed[f.name]));
        if (terms.includes(undefined)) return undefined;
        const record = `(⟨${text(a.failed._tag)}${terms.length ? `, ${terms.join(", ")}` : ""}⟩ : _root_.${a.failed.lean})`;
        return `Js.Answer.value (Js.Settled.failed (Proofci.Effects.Failure.${a.failed.ctor} ${record}))`;
      }
      const inner = term(effect.returns.value, a.value);
      return inner === undefined ? undefined : `Js.Answer.value (Js.Settled.fulfilled ${inner})`;
    }
    return `Js.Answer.value ${term(effect.returns, a.value)}`;
  };
  const arms = trace.map((call, i) => {
    const effect = effects.find(e => e.id === call.id);
    return `| ${i}, ${op(call.id)} => ${answer(effect, call.answer)}`;
  });
  const oracle = `(fun op _ hist => match hist.length, op with ${arms.join(" ")} | _, _ => Js.Answer.reject ⟨${text("Error")}, ${text("the test's world has no more answers")}⟩)`;
  if (trace.some((call, i) => {
    const effect = effects.find(e => e.id === call.id);
    return effect && answer(effect, call.answer) === undefined;
  })) return undefined;
  const checks = trace.map((call, i) => {
    const effect = effects.find(e => e.id === call.id);
    const terms = effect.params.map((type, j) => term(type, call.args[j]));
    if (terms.includes(undefined)) return undefined;
    const arg = terms.length === 0 ? "()" : terms.length === 1 ? terms[0] : `(${terms.join(", ")})`;
    // A world whose `Op` has one constructor makes `⟨op, a, _⟩` exhaustive on an
    // event: the `| _ =>` arm would fail Lean's redundant-alternative check.
    return `(match e${i} with | ⟨${op(call.id)}, a, _⟩ => decide (a = ${arg})${singleOp ? "" : " | _ => false"})`;
  });
  if (checks.includes(undefined)) return undefined;
  const pattern = `[${trace.map((_, i) => `e${i}`).join(", ")}]`;
  const trace_ = `(fun h => match h with | ${pattern} => ${checks.length ? checks.join(" && ") : "true"} | _ => false)`;
  return { oracle, trace: trace_ };
}

// `Schema.decodeUnknownEffect(…)` (and `decodeEffect`/`encodeEffect`/`encodeUnknownEffect`)
// in emitted JavaScript, routed through `globalThis.__proofciSchemaCall` so `runAsync` can
// answer a declared schema from the world. Only names bound by `import { Schema } from
// "effect"` or `import * as X from "effect/Schema"` are touched; without the hook (a
// module-level decoder built while the module loads) the real member runs.
export function schemaHooks(js) {
  if (!/\beffect(\/Schema)?["']/.test(js)) return js;
  const file = ts.createSourceFile("out.mjs", js, ts.ScriptTarget.ES2022, true);
  const locals = new Set();
  for (const statement of file.statements) {
    if (!ts.isImportDeclaration(statement) || !ts.isStringLiteral(statement.moduleSpecifier)) continue;
    const from = statement.moduleSpecifier.text;
    const bindings = statement.importClause?.namedBindings;
    if (!bindings) continue;
    if (from === "effect" && ts.isNamedImports(bindings)) {
      for (const el of bindings.elements) if ((el.propertyName ?? el.name).text === "Schema") locals.add(el.name.text);
    } else if (from === "effect/Schema" && ts.isNamespaceImport(bindings)) locals.add(bindings.name.text);
  }
  if (!locals.size) return js;
  const sites = [];
  const visit = node => {
    if (ts.isCallExpression(node) && ts.isPropertyAccessExpression(node.expression)
        && ts.isIdentifier(node.expression.expression) && locals.has(node.expression.expression.text)
        && Object.hasOwn(SCHEMA_OPS, node.expression.name.text)) {
      sites.push({ start: node.getStart(file), open: node.arguments.pos, member: node.expression.name.text, callee: node.expression.getText(file) });
    }
    ts.forEachChild(node, visit);
  };
  visit(file);
  let out = js;
  for (const site of sites.sort((a, b) => b.start - a.start)) {
    const hook = `(globalThis.__proofciSchemaCall ?? ((_m, f, ...a) => f(...a)))(${JSON.stringify(site.member)}, ${site.callee}, `;
    out = out.slice(0, site.start) + hook + out.slice(site.open);
  }
  return out;
}

// file -> the names `compile` must emit for `decode:`/`encode:` schema constants.
export function schemaConsts(effects) {
  const names = {};
  for (const e of effects) if (e.schema) (names[e.schema.file] ??= []).push(e.schema.name);
  return names;
}

// file -> the `service:` tag names it declares, for `compile`'s `expose`. With
// `files` (the base's emit set), every tag is offered to every file: a tag can sit
// elsewhere on the base (it moved), and `compile` exposes it only where it is declared.
export function serviceTags(services, files) {
  const tags = {};
  for (const s of services) {
    const [file, tag] = s.service.split("::");
    for (const f of files ?? [file]) (tags[f] ??= []).push(tag);
  }
  return tags;
}

// A tag class from its compiled module: a private one went out as `__proofci_<tag>`.
function tagClassOf(mod, tag) {
  return mod?.[`__proofci_${tag}`] ?? mod?.[tag] ?? mod?.default?.[tag];
}

// Trailing optional parameters can be left off a JavaScript call entirely.
// The input value `undefined` and a shorter argument list mean the same thing
// there, but the comparison exercises both spellings because runtimes,
// transpilers and variadic wrappers often expose the difference through
// `arguments.length`. Early deterministic cases cover one omission and one
// explicit `undefined`; later cases come from the ordinary generator.
export function trailingOptionalInputs(inputs, params, index) {
  let trailing = 0;
  for (let i = params.length - 1; i >= 0; i--) {
    if (params[i].kind !== "optional" || params[i].effectOption || (params[i].nothing !== "undefined" && !params[i].omittable)) break;
    trailing++;
  }
  if (!trailing) return inputs;
  const out = inputs.slice();
  if (index === 1) out.length -= 1;
  else if (index === 3) {
    for (let i = params.length - trailing; i < params.length; i++) out[i] = undefined;
  }
  return out;
}

export async function differential({ root, out, module, signatures, files, imports = {}, cases = 200, effects = [], literals = {}, services = [], effectsUsed = {}, effectCases = {}, inputCases = {} }) {
  const compiled = join(out, "js");
  // A call on an object (`Class#method`) has no declaration to replace: the object is the stand-in.
  const named = effects.filter(e => e.call.includes("::"));
  const names = named.map(e => e.call.split("::").at(-1));
  const ambiguous = new Set(names.filter((n, i) => names.indexOf(n) !== i));
  // Per file, the names runs need: each module emits only the targets' transitive dependencies.
  const needs = {};
  for (const signature of Object.values(signatures)) (needs[signature.file] ??= []).push(signature.name);
  // A schema constant a `decode:`/`encode:` entry names is emitted (private or not) so the
  // run can tell the hooked decoder which schema it was handed.
  const expose = serviceTags(services);
  for (const [file, names] of Object.entries(schemaConsts(effects))) (expose[file] ??= []).push(...names);
  const isolated = compile(root, files, imports, compiled, named.filter(e => !ambiguous.has(e.call.split("::").at(-1))), needs, expose);
  const leanOut = openSync(join(out, "Differential.lean"), "w");
  const emit = line => writeSync(leanOut, line + "\n");
  const comparesAsync = signatures && Object.values(signatures).some(s => s.async);
  [`import ${module}`, ...(comparesAsync ? ["import ProofciAsync"] : []),
    "open Aeneas Aeneas.Std Result", ""].forEach(emit);
  // Classified verdicts for this generated comparison. They live outside
  // `Js`: the imported runtime already declares `Js.agree` and Lean forbids
  // re-declaring it. The result line keeps its exact legacy shape; the
  // separate class line is data for minimization and is ignored by older
  // replay parsers.
  emit(`namespace ProofciDifferential

def proofciPrintDiffer (label cls : String) : IO Unit := do
  IO.println s!"PROOFCI_DIFF differ {label}"
  IO.println s!"PROOFCI_DIFF_CLASS {label} {cls}"

def agree {α} [DecidableEq α] (label : String) (r : Result α) (expected : Option α) (threw : Bool) : IO Unit :=
  match r.match with
  | .ok v =>
    if some v = expected then
      IO.println s!"PROOFCI_DIFF agree {label}"
    else if threw then
      proofciPrintDiffer label "return-vs-throw"
    else
      proofciPrintDiffer label "value-mismatch"
  | .vis (.fail .panic) _ =>
    if threw then
      IO.println s!"PROOFCI_DIFF agree {label}"
    else
      proofciPrintDiffer label "throw-vs-return"
  | _ => IO.println s!"PROOFCI_DIFF failed {label}"
`);
  if (comparesAsync) emit(`
def agreeAsync {W : Js.World} {α ε : Type} [DecidableEq α] [DecidableEq ε] (label : String)
    (r : Result (Js.Settled α ε × W.Hist)) (expected : Option (Js.Settled α ε)) (trace : W.Hist → Bool) : IO Unit :=
  match r.match with
  | .ok (v, h) =>
    let same : Bool := match v, expected with
      | .fulfilled a, some (.fulfilled b) => decide (a = b)
      | .failed e, some (.failed e') => decide (e = e')
      | .rejected e, some (.rejected e') => decide (e = e')
      | _, _ => false
    if same && trace h then
      IO.println s!"PROOFCI_DIFF agree {label}"
    else if same then
      proofciPrintDiffer label "trace-mismatch"
    else if trace h then
      proofciPrintDiffer label "value-mismatch"
    else
      proofciPrintDiffer label "value-and-trace-mismatch"
  | _ => IO.println s!"PROOFCI_DIFF failed {label}"

def agreeDefectAsync {W : Js.World} {α ε : Type} (label : String)
    (r : Result (Js.Settled α ε × W.Hist)) : IO Unit :=
  match r.match with
  | .ok _ => proofciPrintDiffer label "return-vs-defect"
  | .vis (.fail .assertionFailure) _ => IO.println s!"PROOFCI_DIFF agree {label}"
  | _ => IO.println s!"PROOFCI_DIFF failed {label}"

end ProofciDifferential
`);
  if (!comparesAsync) emit("end ProofciDifferential\n");
  const witnessOut = openSync(join(out, "inputs.json"), "w");
  const tsOut = openSync(join(out, "inputs-ts.json"), "w");
  writeSync(witnessOut, "{");
  writeSync(tsOut, "{");
  let openTarget = null;
  const encodedCases = {};
  const witness = (target, args, inputs, label, trace = null, overload = null) => {
    if (openTarget !== target) {
      writeSync(witnessOut, `${openTarget === null ? "" : "],"}${JSON.stringify(target)}:[`);
      writeSync(tsOut, `${openTarget === null ? "" : "],"}${JSON.stringify(target)}:[`);
      openTarget = target;
    } else writeSync(witnessOut, ","), writeSync(tsOut, ",");
    writeSync(witnessOut, JSON.stringify(args));
    writeSync(tsOut, JSON.stringify(show(inputs)));
    (encodedCases[target] ??= {})[label] = {
      inputs: inputs.map(encodeValue),
      ...(trace ? { trace: encodeTrace(trace) } : {}),
      ...(overload === null ? {} : { overload }),
    };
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
    // this target's failure, not everyone's. The reason names the import that crashed — the
    // deepest emitted module in the error's stack — so the reader knows what to move or split.
    const loaded = await loadModule(out, join(compiled, module_(signature.file)))
      .catch(error => {
        const stack = String(error?.stack ?? "");
        const blame = files.filter(f => stack.includes(`/${module_(f)}`)).sort((a, b) => module_(b).length - module_(a).length)[0];
        const source = blame ?? null;
        skipped.push(`${target}: the module could not be run${source ? ` — the import of \`${source}\` failed` : ""}: ${error?.message ?? error}`);
        return null;
      });
    if (!loaded) continue;
    const fn = loaded[`__proofci_${signature.name}`] ?? loaded[signature.name];
    // Decimals are generated as strings and materialized as the real installed
    // `BigNumber`, so the oracle the comparison settles against is always the
    // pinned package — never a reimplementation.
    // Only decimal *inputs* need the package: a decimal result arrives as the
    // `BigNumber` the function itself built, which `term` already reads.
    const usesDec = [signature.params, ...(signature.overloads ?? []).flatMap(a => a.params)]
      .some(p => JSON.stringify(p).includes("\"kind\":\"decimal\""));
    const BN = usesDec ? await bignumberModule(root).catch(() => null) : null;
    if (usesDec && !BN) { skipped.push(`${target}: the \`bignumber.js\` package could not be loaded`); continue; }
    // An `Option` input is the pinned `effect` package's own `Option` value.
    const usesOption = [signature.params, ...(signature.overloads ?? []).map(a => a.params)].some(describesOption);
    const optionNs = usesOption ? await effectModule(root).catch(() => null) : null;
    if (usesOption && !optionNs) { skipped.push(`${target}: the \`effect\` package could not be loaded`); continue; }
    const argV = (v, i) => BN || optionNs ? materialize(BN, signature.params[i], v, optionNs) : v;
    // A fresh generator per case: the first cases are small (empty arrays, 0/1,
    // hypothesis literals), so hypotheses with a trivial or boundary witness are
    // actually exercised; later cases are random. Correlated generation inside a
    // case (see `pooled`) covers hypotheses that equate two inputs.
    const targetSeed = seed++;
    const SMALL = 4;
    const valueFor = index => generator(targetSeed * 1000 + index, literals[target] ?? {}, index < SMALL);
    if (signature.async) {
      if ([...ambiguous].length) { skipped.push(`${target}: two effects have the same function name`); continue; }
      // An `Effect`-returning function is run as an Effect program: `runPromiseExit` ends it in an
      // `Exit`, and a `Failure` exit's error is compared on its `_tag` and declared fields.
      const effectNs = signature.result?.kind === "effect"
        ? await effectModule(root).catch(() => null) : null;
      if (signature.result?.kind === "effect" && !effectNs) {
        skipped.push(`${target}: the \`effect\` package could not be loaded`); continue;
      }
      // Each `service:` entry's tag class comes from the compiled module of the file that
      // declares it; `runAsync` provides the stand-in under it with `Effect.provideService`.
      const targetServices = effectNs && services.length
        ? await Promise.all(services.map(async s => {
          const [file, tag] = s.service.split("::");
          const mod = await loadModule(out, join(compiled, module_(file))).catch(() => null);
          return { ...s, tag, tagClass: tagClassOf(mod, tag) };
        }))
        : [];
      // A service this target looks up that has no tag class would run without its
      // stand-in and die at the lookup, which the model never does: skip the target.
      const used = effectsUsed[target];
      const unresolved = targetServices.filter(s => !s.tagClass && (!used || used.includes(s.id)));
      if (unresolved.length) {
        skipped.push(`${target}: the \`service:\` tag ${unresolved.map(s => `\`${s.service}\``).join(", ")} could not be loaded from its module`);
        continue;
      }
      // Each `decode:`/`encode:` schema constant, from the module that declares it.
      const schemaEntries = effects.filter(e => e.schema && (!used || used.includes(e.id)));
      const schemas = new Map();
      let missingSchema;
      for (const e of schemaEntries) {
        const mod = await loadModule(out, join(compiled, module_(e.schema.file))).catch(() => null);
        const value = tagClassOf(mod, e.schema.name);
        if (value === undefined || value === null) { missingSchema = e; break; }
        if (!schemas.has(value)) schemas.set(value, {});
        schemas.get(value)[e.schema.direction] = e;
      }
      // Without the constant the real schema would run where the model asks the world.
      if (missingSchema) {
        skipped.push(`${target}: the \`${missingSchema.schema.direction}:\` schema \`${missingSchema.schema.file}::${missingSchema.schema.name}\` could not be loaded from its module`);
        continue;
      }
      let unmodelled = 0;
      const encodedScript = (inputCases[target] ?? []).filter(entry => entry.overload === undefined || entry.overload === null);
      // Scripted inputs use the replay encoding (`{"__proofciValue": "undefined"}`, bigints).
      const scripted = effectCases[target]?.map(entry => ({ ...entry, inputs: entry.inputs.map(decodeValue) })) ?? (encodedScript.length ? encodedScript.map(entry => ({
        inputs: entry.inputs.map(decodeValue),
        trace: entry.trace === undefined ? null : entry.trace,
      })) : undefined);
      const total = scripted ? scripted.length : cases;
      for (let index = 0; index < total; index += 1) {
        const generated = signature.params.map(valueFor(index));
        const inputs = scripted ? scripted[index].inputs : trailingOptionalInputs(generated, signature.params, index);
        const script = scripted?.[index].trace;
        const { outcome, trace } = await runAsync(fn, inputs.map(cloneInput).map(argV), effects, seed * 1000 + index, false, effectNs, targetServices, script, schemas);
        let expected;
        if ("exit" in outcome) {
          expected = expectedExit(effectNs, signature.result, outcome.exit);
        } else if ("value" in outcome) {
          const t = term(signature.result, outcome.value);
          if (t !== undefined) expected = `(Js.Settled.fulfilled ${t})`;
        } else if (outcome.error instanceof Error) {
          expected = `(Js.Settled.rejected ⟨${text(outcome.error.name)}, ${text(outcome.error.message)}⟩)`;
        }
        const args = signature.params.map((type, i) => term(type, inputs[i]));
        const run = replay(trace, effects, effects.length === 1);
        labels.push(`${target} ${show(inputs)}`);
        const label = labels.length - 1;
        if (args.includes(undefined) || !run) { emit(`#eval IO.println "PROOFCI_DIFF failed ${label}"`); continue; }
        witness(target, args, inputs, label, trace);
        const model = `(_root_.${signature.lean} ${typeArgs}${args.join(" ")} ${run.oracle} ([] : Proofci.Effects.world.Hist))`;
        if (expected === "defect") {
          emit(`#eval ProofciDifferential.agreeDefectAsync "${label}" ${model}`);
        } else if (expected === "undeclared") {
          // Node failed on a `_tag` the signature doesn't declare: the model can't agree.
          emit(`#eval IO.println "PROOFCI_DIFF differ ${label}"`);
          emit(`#eval IO.println "PROOFCI_DIFF_CLASS ${label} undeclared-effect"`);
        } else if (expected === "unmodelled") {
          unmodelled++;
          emit(`#eval IO.println "PROOFCI_DIFF skipped ${label}"`);
        } else {
          emit(`#eval ProofciDifferential.agreeAsync "${label}" ${model} ${expected === undefined ? "none" : `(some ${expected})`} ${run.trace}`);
        }
      }
      // A target whose cases all left Node's outcome unmodelled compared nothing — that
      // must not pass silently, so it reports as left-the-model rather than agreeing.
      if (unmodelled === total) {
        skipped.push(`${target}: every case produced an unmodelled Node outcome (an interrupt or a value the model can't write)`);
      } else if (unmodelled) {
        skipped.push(`${target}: ${unmodelled} of ${total} cases produced an unmodelled Node outcome`);
      }
      continue;
    }
    const hasInputScript = Object.prototype.hasOwnProperty.call(inputCases, target);
    const mainInputScript = hasInputScript
      ? (inputCases[target] ?? []).filter(entry => entry.overload === undefined || entry.overload === null)
      : null;
    const mainTotal = mainInputScript ? mainInputScript.length : cases;
    for (let index = 0; index < mainTotal; index += 1) {
      const inputs = mainInputScript ? mainInputScript[index].inputs.map(decodeValue)
        : trailingOptionalInputs(signature.params.map(valueFor(index)), signature.params, index);
      const jsInputs = inputs.map(cloneInput).map(argV);
      let expected, threw = false;
      try {
        expected = term(signature.result, fn(...jsInputs));
      } catch {
        threw = true;
      }
      const args = signature.params.map((type, i) => term(type, inputs[i]));
      labels.push(`${target} ${show(inputs)}`);
      const label = labels.length - 1;
      if (args.includes(undefined)) { emit(`#eval IO.println "PROOFCI_DIFF failed ${label}"`); continue; }
      witness(target, args, inputs, label);
      emit(`#eval ProofciDifferential.agree "${label}" (_root_.${signature.lean} ${typeArgs}${args.join(" ")}) `
        + (expected === undefined ? "none" : `(some ${expected})`) + ` ${threw}`);
    }
    // Each declared overload form (`{lean, curried, params, result}`) is a
    // second way to call the same function: `f(extras…)(data)` for a `purry`
    // data-last overload. The input list is extras then data; `curried` splits
    // it between the two Node applications, while the model takes them all.
    for (const [overloadIndex, alt] of (signature.overloads ?? []).entries()) {
      const overloadInputScript = hasInputScript
        ? (inputCases[target] ?? []).filter(entry => entry.overload === overloadIndex)
        : null;
      const overloadTotal = overloadInputScript ? overloadInputScript.length : cases;
      for (let index = 0; index < overloadTotal; index += 1) {
        const inputs = overloadInputScript ? overloadInputScript[index].inputs.map(decodeValue)
          : trailingOptionalInputs(alt.params.map(valueFor(index)), alt.params, index);
        let expected, threw = false;
        try {
          const jsInputs = inputs.map(cloneInput).map((v, i) => BN || optionNs ? materialize(BN, alt.params[i], v, optionNs) : v);
          const curried = fn(...jsInputs.slice(0, alt.curried));
          expected = term(alt.result, curried(...jsInputs.slice(alt.curried)));
        } catch {
          threw = true;
        }
        const args = alt.params.map((type, i) => term(type, inputs[i]));
        labels.push(`${target} ${show(inputs)}`);
        const label = labels.length - 1;
        if (args.includes(undefined)) { emit(`#eval IO.println "PROOFCI_DIFF failed ${label}"`); continue; }
        witness(target, args, inputs, label, null, overloadIndex);
        emit(`#eval ProofciDifferential.agree "${label}" (_root_.${alt.lean} ${typeArgs}${args.join(" ")}) `
          + (expected === undefined ? "none" : `(some ${expected})`) + ` ${threw}`);
      }
    }
  }
  writeSync(witnessOut, `${openTarget === null ? "" : "]"}}`);
  writeSync(tsOut, `${openTarget === null ? "" : "]"}}`);
  closeSync(leanOut); closeSync(witnessOut); closeSync(tsOut);
  writeFileSync(join(out, "cases.json"), JSON.stringify(labels));
  writeFileSync(join(out, "inputs-encoded.json"), JSON.stringify(encodedCases));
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
  if (typeof conf.exactOptionalPropertyTypes === "boolean") options.exactOptionalPropertyTypes = conf.exactOptionalPropertyTypes;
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
  // Package implementations stay stand-ins. Declaration files remain visible
  // even in a package: compile must say their runtime is unavailable by policy
  // rather than mistake the declaration itself for a runnable stand-in.
  return abs.includes("/node_modules/") && !ts.isDeclarationFileName(abs) ? undefined : abs;
};

// Directories that hold no package code (committed mutants), as real paths.
let skippedDirs = new Set();

const insidePath = (root, path) => {
  const rel = relative(root, path);
  return rel === "" || (rel && rel !== ".." && !rel.startsWith("../") && !rel.startsWith("..\\") && !isAbsolute(rel));
};

const realpathInside = (path, root) => {
  try {
    const real = realpathSync(path);
    return insidePath(root, real) ? real : null;
  } catch { return null; }
};

// The .ts sources under a directory, skipping what is not shipped package code.
function sourceFiles(dir) {
  const out = [];
  let root;
  try { root = realpathSync(dir); } catch { return out; }
  const walk = d => {
    for (const e of readdirSync(d, { withFileTypes: true })) {
      if (e.name === "node_modules" || e.name === "dist" || e.name === "build" || e.name.startsWith(".")) continue;
      if (e.isSymbolicLink()) continue;
      const path = join(d, e.name);
      const real = realpathInside(path, root);
      if (!real) continue;
      if (e.isDirectory()) {
        if (!skippedDirs.size || !skippedDirs.has(real)) walk(real);
      } else if (/\.(ts|tsx|mts|cts|js|jsx|mjs|cjs)$/.test(e.name) && !ts.isDeclarationFileName(e.name)) out.push(real);
    }
  };
  walk(root);
  return out;
}

// Top-level constructs whose body references the matched identifiers: functions
// (isolatable) and class members (not — a method needs its class, which the run
// cannot rebuild).
function referencing(source, matches) {
  const hits = [];
  const mentions = node => {
    const bindsName = (pattern, name) => {
      if (!pattern) return false;
      if (ts.isIdentifier(pattern)) return pattern.text === name;
      if (ts.isObjectBindingPattern(pattern) || ts.isArrayBindingPattern(pattern))
        return pattern.elements.some(el => bindsName(el.name ?? el, name));
      return false;
    };
    // Whether the occurrence names a binding in a scope that encloses it, rather
    // than the module-level target: an enclosing function's parameter or `var`,
    // a `let`/`const`/function/class declared in an enclosing block, or a
    // for-in/of or catch binding. Names confined to sibling blocks don't reach.
    const shadowed = id => {
      for (let p = id.parent; p && !ts.isSourceFile(p); p = p.parent) {
        // A class static block scopes its `var`s like a function does.
        if (ts.isFunctionLike(p) || ts.isClassStaticBlockDeclaration(p)) {
          // A named function/class expression binds its own name inside itself — a
          // recursive `helper(n-1)` names it, not the module-level `helper`.
          if ((ts.isFunctionExpression(p) || ts.isClassExpression(p)) && p.name?.text === id.text)
            return true;
          // Parameters bind in the defaults and the body, but never in a computed
          // member name, which is evaluated before they exist.
          if ((!p.name || id.pos > p.name.end)
              && p.parameters?.some(q => bindsName(q.name, id.text))) return true;
          // `var` is the one declaration whose scope is the whole body;
          // `let`/`const` and declarations are caught at their own block below.
          if (p.body && id.pos > p.body.pos) {
            let local = false;
            const w = n => {
              if (local) return;
              // A class static block is its own scope: its `var`s stay inside.
              if (n !== p.body && (ts.isFunctionLike(n) || ts.isClassStaticBlockDeclaration(n))) return;
              if (ts.isVariableDeclaration(n) && ts.isVariableDeclarationList(n.parent)
                  && !(n.parent.flags & (ts.NodeFlags.Let | ts.NodeFlags.Const | ts.NodeFlags.Using))
                  && bindsName(n.name, id.text))
                local = true;
              else n.forEachChild(w);
            };
            w(p.body);
            if (local) return true;
          }
        } else if (ts.isBlock(p)) {
          // A `let`/`const`/declaration binds its whole block — a closure that runs
          // after the declaration resolves to it even though the text comes first.
          for (const s of p.statements)
            if ((ts.isVariableStatement(s) && s.declarationList.declarations.some(d => bindsName(d.name, id.text)))
                || ((ts.isFunctionDeclaration(s) || ts.isClassDeclaration(s)) && s.name?.text === id.text))
              return true;
        } else if (p.kind === ts.SyntaxKind.CaseBlock) {
          // Every clause of a switch shares the case block's one lexical scope.
          for (const clause of p.clauses)
            for (const s of clause.statements)
              if ((ts.isVariableStatement(s) && s.declarationList.declarations.some(d => bindsName(d.name, id.text)))
                  || ((ts.isFunctionDeclaration(s) || ts.isClassDeclaration(s)) && s.name?.text === id.text))
                return true;
        } else if (ts.isForInOrOfStatement(p) && ts.isVariableDeclarationList(p.initializer)
            && p.initializer.declarations.some(d => bindsName(d.name, id.text))) return true;
        else if (ts.isCatchClause(p) && bindsName(p.variableDeclaration?.name, id.text)) return true;
      }
      return false;
    };
    let hit = false;
    const visit = n => {
      if (hit) return;
      if (ts.isIdentifier(n) && matches(n)) {
        // In `ns.name` the binding that matters is `ns`, not the property name.
        const parent = n.parent;
        const bound = ts.isPropertyAccessExpression(parent) && parent.name === n
          ? parent.expression : n;
        if (!ts.isIdentifier(bound) || !shadowed(bound)) hit = true;
      } else n.forEachChild(visit);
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
export function callersOf(packageRoot, repository, file, name, resolve) {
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
    if (t.kind === ts.SyntaxKind.BigIntKeyword) return { kind: "bigint" };
    if (t.kind === ts.SyntaxKind.StringKeyword) return { kind: "string" };
    if (ts.isArrayTypeNode(t)) return { kind: "array", item: describe(t.elementType) };
    if (ts.isTupleTypeNode(t)) return { kind: "tuple", elements: t.elements.map(describe) };
    if (ts.isTypeOperatorNode(t) && ts.isArrayTypeNode(t.type))
      return { kind: "array", item: describe(t.type.elementType) };        // readonly T[]
    if (ts.isTypeOperatorNode(t) && ts.isTupleTypeNode(t.type))
      return { kind: "tuple", elements: t.type.elements.map(describe) };   // readonly [A, B]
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

// A few boundary values per input kind — the first case every comparison runs.
// A change like `limit &&` → `limit !== null` only differs at an edge (0, empty),
// and the generated cases may not draw one.
function edgeValues(type, generate) {
  switch (type?.kind) {
    case "number": return [0, 1, -1];
    case "double": return [0, 0.5, -1];
    case "bigint": return [0n, 1n, -1n];
    case "boolean": return [false, true];
    case "string": return ["", "a"];
    case "constant": return [constantValue(type)];
    case "template": return [type.prefix + type.suffix, type.prefix + "a" + type.suffix];
    case "union": return type.options.flatMap(option => edgeValues(option, generate).slice(0, 2)).slice(0, 8);
    case "optional":
      return [...(type.both ? [null, undefined] : [type.nothing === "undefined" ? undefined : null]),
        ...edgeValues(type.inner, generate).slice(0, 2)];
    case "array": return [[], edgeValues(type.item, generate).slice(0, 1)];
    case "tuple":
      return [type.elements.map(element => {
        const edges = edgeValues(element, generate);
        return edges.length ? edges[0] : generate(element);
      })];
    case "record": {
      // Generating once registers the record (and the types it nests) so a
      // recursive field below resolves instead of throwing in the generator.
      generate(type);
      const present = type.fields.map(f => {
        const edgeType = f.omittable && f.type.kind === "optional" && f.type.presentUndefined === false ? f.type.inner : f.type;
        return [f.name, edgeValues(edgeType, generate)[0]];
      });
      const full = Object.fromEntries(present);
      if (!type.fields.some(f => f.omittable)) return [full];
      const requiredOnly = Object.fromEntries(present.filter(([name]) => !type.fields.find(f => f.name === name).omittable));
      return [requiredOnly, full];
    }
    case "dict": return [{}];
    // A kind this table cannot type: take a generated value rather than guess —
    // an input outside the declared type could differ on both sides without
    // meaning the refactor changed a valid call.
    default: return [generate(type)];
  }
}

function* edgeInputs(params, generate) {
  const rows = params.map(t => edgeValues(t, generate));
  let total = rows.reduce((n, r) => n * r.length, 1);
  if (total > 32) total = 32;
  for (let index = 0; index < total; index += 1) {
    let rest = index;
    yield rows.map(r => { const v = r[rest % r.length]; rest = Math.floor(rest / r.length); return v; });
  }
}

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
      // A declaration is resolution evidence, not a runnable module: compile
      // follows the implementation beside it (or records why it cannot). Never
      // parse it as part of the ordinary module walk.
      if (!ts.isDeclarationFileName(abs)) queue.push(relative(realRoot, abs));
    }
  }
  return { files, imports };
}

// Every runnable module a compile emitted or copied, relative path -> text.
// Copied CommonJS/JSON runtime files are part of the behaviour proof too:
// identical `.mjs` wrappers around different copied implementations are not
// identical behaviour.
function emitted(dir) {
  const all = {};
  if (!existsSync(dir)) return all;
  const walk = sub => {
    for (const entry of readdirSync(join(dir, sub), { withFileTypes: true })) {
      const path = join(sub, entry.name);
      if (entry.isDirectory()) walk(path);
      else if (/\.(mjs|cjs|js|json)$/.test(entry.name)) all[path] = readFileSync(join(dir, path), "utf8");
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

// Test and generated files are not shipped package code; they never count as changed
// modules and their exports are not compared.
const TEST_FILE = /[._-](test|spec|stories|e2e)\.[cm]?[jt]sx?$/;

// The package's .ts modules that differ between the base checkout and the pull
// request's — added or modified files. A PR that touches no TypeScript module
// returns an empty set and the broad check does no work at all.
// A dependency bump changes behavior too: a changed, added or deleted
// package.json or lockfile — the package's own or an ancestor's up to the
// repository root — affects every module that imports a package (a
// non-relative specifier).
const PACKAGE_FILES = ["package.json", "package-lock.json", "npm-shrinkwrap.json",
  "yarn.lock", "pnpm-lock.yaml", "bun.lock", "bun.lockb"];
function dependenciesChanged(root, base, headLimit, baseLimit) {
  const realRoot = realpathSync(root);
  const realBase = existsSync(base) ? realpathSync(base) : null;
  return PACKAGE_FILES.some(name => {
    // The first ancestor that has the file on either side decides.
    for (let headDir = realRoot, baseDir = realBase; ; headDir = dirname(headDir), baseDir = baseDir && dirname(baseDir)) {
      const headFile = join(headDir, name), baseFile = baseDir && join(baseDir, name);
      const headHas = existsSync(headFile), baseHas = !!(baseFile && existsSync(baseFile));
      if (headHas || baseHas) return headHas !== baseHas || !readFileSync(baseFile).equals(readFileSync(headFile));
      if (headDir === headLimit || baseDir === baseLimit || headDir === dirname(headDir) || (baseDir && baseDir === dirname(baseDir))) return false;
    }
  });
}

function changedModules(base, root, packageChanged) {
  const realRoot = realpathSync(root);
  // A base without the package at all (a first adoption that adds one) counts
  // every module as changed — but none of its exports have a base version.
  const realBase = existsSync(base) ? realpathSync(base) : null;
  const changed = new Set();
  for (const abs of sourceFiles(root)) {
    const rel = relative(realRoot, abs);
    if (TEST_FILE.test(rel)) continue;
    const other = realBase && join(realBase, rel);
    if (!other || !existsSync(other) || readFileSync(other, "utf8") !== readFileSync(abs, "utf8")) changed.add(rel);
  }
  // A deletion is a change too. Runtime files especially matter here: deleting
  // `types.js` leaves `types.d.ts` and every TypeScript source byte unchanged,
  // but the importer can no longer run.
  if (realBase) {
    for (const abs of sourceFiles(base)) {
      const rel = relative(realBase, abs);
      if (!TEST_FILE.test(rel) && !existsSync(join(realRoot, rel))) changed.add(rel);
    }
  }
  if (packageChanged) {
    const bare = s => (ts.isImportDeclaration(s) || ts.isExportDeclaration(s)) && s.moduleSpecifier
      && ts.isStringLiteral(s.moduleSpecifier) && !s.moduleSpecifier.text.startsWith(".");
    for (const abs of sourceFiles(root)) {
      const rel = relative(realRoot, abs);
      if (TEST_FILE.test(rel) || changed.has(rel)) continue;
      const source = ts.createSourceFile(rel, readFileSync(abs, "utf8"), ts.ScriptTarget.ES2022, true);
      if (source.statements.some(bare)) changed.add(rel);
    }
  }
  return changed;
}

// The changed modules plus every module that reaches one through the pull
// request's own import graph: an unchanged file's exports can behave
// differently only because a module it imports changed. A literal relative
// `require` can also change meaning while every source byte stays unchanged —
// a nested package `main` redirect, a deleted entry point with a valid fallback,
// or local JSON data it loads. Those cases seed the importer itself.
function affectedModules(root, base, changed, files, resolve) {
  const realRoot = realpathSync(root);
  const realBase = existsSync(base) ? realpathSync(base) : null;
  const affected = new Set(changed);
  const queue = [...changed];
  const importers = new Map();
  const known = new Set(files);
  const affect = file => {
    if (affected.has(file)) return;
    affected.add(file);
    queue.push(file);
  };
  const addEdge = (dependency, importer) => {
    if (!known.has(dependency) && !changed.has(dependency)) return;
    (importers.get(dependency) ?? importers.set(dependency, []).get(dependency)).push(importer);
  };
  // TypeScript may resolve `./types` to `types.d.ts`, but the runtime edge is
  // to the `types.js` Node loads beside it. When that file was deleted, the
  // edge still has to reach the changed set or the deletion is invisible.
  const runtimeEdge = abs => {
    if (!ts.isDeclarationFileName(abs)) return relative(realRoot, abs);
    const implementation = declarationImplementation(abs);
    if (implementation) {
      const runtime = relative(realRoot, implementation);
      if (known.has(runtime)) return runtime;
    } else {
      const missing = declarationImplementationPath(abs);
      if (missing) {
        const runtime = relative(realRoot, missing);
        if (changed.has(runtime)) return runtime;
      }
    }
    return relative(realRoot, abs);
  };
  const resolutionKey = (path, sideRoot) => relative(sideRoot, path);
  const localJson = (path, sideRoot) => path.endsWith(".json")
    && insideComparedProject(sideRoot, path) && !packagePath(path);
  for (const file of files) {
    const text = readFileSync(join(root, file), "utf8");
    const source = ts.createSourceFile(file, text, ts.ScriptTarget.ES2022, true, scriptKind(file));
    const moduleSpecs = source.statements.flatMap(s => s.moduleSpecifier?.text ? [{ spec: s.moduleSpecifier.text, require: false }] : []);
    const specs = [...moduleSpecs, ...staticRequireCalls(text, file, source).calls.map(call => ({ spec: call.spec, require: true }))];
    for (const { spec, require: nodeRequire } of specs) {
      if (nodeRequire && !spec.startsWith(".")) continue;
      const containing = join(root, file);
      const resolution = nodeRequire ? resolveLiteralRequire(spec, containing) : null;
      const abs = nodeRequire ? resolution.path : resolve(spec, containing);
      if (nodeRequire && realBase && existsSync(join(realBase, file))) {
        const baseResolution = resolveLiteralRequire(spec, join(realBase, file));
        const changedResolution = !!abs !== !!baseResolution.path
          || !!(abs && baseResolution.path)
            && resolutionKey(abs, realRoot) !== resolutionKey(baseResolution.path, realBase);
        if (changedResolution) affect(file);
        else if (abs && baseResolution.path && localJson(abs, realRoot) && localJson(baseResolution.path, realBase)
            && !readFileSync(baseResolution.path).equals(readFileSync(abs))) affect(file);
      }
      if (abs) { addEdge(runtimeEdge(abs), file); continue; }
      if (!nodeRequire) continue;
      // A deleted target cannot be resolved. Without reimplementing module
      // resolution, connect the literal path conservatively: `x` can mean
      // `x.js` or an entry point below `x/`; `x.js` means only that file.
      const raw = relative(realRoot, join(dirname(containing), spec));
      for (const target of new Set([...known, ...changed])) {
        if (target === raw || target.startsWith(`${raw}.`) || target.startsWith(`${raw}/`)) addEdge(target, file);
      }
    }
  }
  while (queue.length) {
    const file = queue.pop();
    for (const importer of importers.get(file) ?? []) {
      if (affected.has(importer)) continue;
      affected.add(importer);
      queue.push(importer);
    }
  }
  return affected;
}

// The exported functions a module declares locally: `{ public name, local name, node }`.
// `export {x as y}` reports under `y` but is emitted and looked up as `x`; re-exports
// of another module's functions are not listed (that module lists them itself).
function exportedFunctions(source) {
  const locals = new Map(), found = new Map();
  const isFn = init => init && (ts.isArrowFunction(init) || ts.isFunctionExpression(init));
  for (const s of source.statements) {
    const exported = (ts.getModifiers?.(s) ?? []).some(m => m.kind === ts.SyntaxKind.ExportKeyword);
    if (ts.isFunctionDeclaration(s) && s.name && s.body) {
      locals.set(s.name.text, s);
      if (exported) found.set(s.name.text, s.name.text);
    } else if (ts.isVariableStatement(s)) {
      for (const d of s.declarationList.declarations)
        if (ts.isIdentifier(d.name) && isFn(d.initializer)) {
          locals.set(d.name.text, d.initializer);
          if (exported) found.set(d.name.text, d.name.text);
        }
    } else if (ts.isExportDeclaration(s) && !s.moduleSpecifier && s.exportClause
               && ts.isNamedExports(s.exportClause)) {
      for (const el of s.exportClause.elements) {
        const local = (el.propertyName ?? el.name).text;
        if (locals.has(local)) found.set(el.name.text, local);
      }
    }
  }
  return [...found].map(([name, local]) => ({ name, local, node: locals.get(local) }));
}

// The local name a base file exports a public `name` under, and the file that
// declares it — `{local, file}`. `x` for `export {x as name}`, `name` for
// `export function name`; a named re-export (`export {a as name} from "./m"`)
// is followed to the declaring module. Compared sides use each side's own
// local name: an `export {x as y}` repointed at a different helper compares
// the two public behaviours, not the same helper twice.
function baseExportLocal(source, name, baseDir, file, depth = 0) {
  const decls = new Map(), aliases = new Map(), reexports = new Map();
  for (const s of source.statements) {
    const exported = (ts.getModifiers?.(s) ?? []).some(m => m.kind === ts.SyntaxKind.ExportKeyword);
    if (ts.isFunctionDeclaration(s) && s.name) decls.set(s.name.text, exported);
    else if (ts.isVariableStatement(s)) {
      for (const d of s.declarationList.declarations)
        if (ts.isIdentifier(d.name)) decls.set(d.name.text, exported);
    } else if (ts.isExportDeclaration(s) && s.exportClause && ts.isNamedExports(s.exportClause)) {
      // Type-only exports (export type {T}, export {type T}) name no callable
      // value — treating one as the export's base would compare against an
      // unrelated runtime sibling of the same name.
      for (const el of s.exportClause.elements) {
        if (s.isTypeOnly || el.isTypeOnly) continue;
        if (s.moduleSpecifier) reexports.set(el.name.text,
          [(el.propertyName ?? el.name).text, s.moduleSpecifier.text]);
        else aliases.set(el.name.text, (el.propertyName ?? el.name).text);
      }
    }
  }
  if (aliases.has(name)) return { local: aliases.get(name), file };
  if (decls.get(name)) return { local: name, file };
  if (depth < 3 && reexports.has(name)) {
    const [inner, spec] = reexports.get(name);
    const dir = dirname(join(baseDir, file));
    for (const candidate of [spec + ".ts", spec + ".tsx", spec + "/index.ts", spec + "/index.tsx"]) {
      const declFile = relative(join(baseDir), resolve(dir, candidate));
      const path = join(baseDir, declFile);
      if (!existsSync(path)) continue;
      try {
        const inner_ = ts.createSourceFile(declFile, readFileSync(path, "utf8"), ts.ScriptTarget.ES2022, true);
        const hit = baseExportLocal(inner_, inner, baseDir, declFile, depth + 1);
        if (hit) return hit;
      } catch { /* an unreadable base module is treated like an absent export */ }
      break;
    }
  }
  return null;
}

// A strict version of `paramKinds`: every parameter maps to a generator input
// kind, or `problem` says which parameter can't be generated and why. Unlike the
// caller signature (which guesses generic numbers), the broad check reports the
// function as not compared rather than feed it inputs outside its declared type.
const INPUT_TYPE_LIMITS = { nodes: 90, depth: 6, union: 16, fields: 24 };

const inputTypeName = (checker, type) => {
  let text;
  try { text = checker.typeToString(type); } catch { text = "<unprintable type>"; }
  return text.length > 140 ? `${text.slice(0, 137)}...` : text;
};

const constantType = (of, value) => ({ kind: "constant", of, ...(of === "undefined" || of === "null" ? {} : { value }) });

function inputTypeProgram(root, files, options) {
  const rootNames = files.map(f => join(root, f)).filter(existsSync);
  if (!rootNames.length) return null;
  try {
    const program = ts.createProgram(rootNames, {
      ...options, target: ts.ScriptTarget.ES2022, module: ts.ModuleKind.ESNext,
      strict: true, skipLibCheck: true, noEmit: true, allowJs: true, checkJs: false,
      jsx: ts.JsxEmit.Preserve,
    });
    const checker = program.getTypeChecker();
    const realRoot = realpathSync(root);
    const sources = new Map();
    for (const source of program.getSourceFiles()) {
      let real;
      try { real = realpathSync(source.fileName); } catch { continue; }
      if (real.startsWith(realRoot + "/")) sources.set(relative(realRoot, real), source);
    }
    return { checker, source: file => sources.get(file) };
  } catch { return null; }
}

function inputDescriber(checker) {
  const state = { nodes: INPUT_TYPE_LIMITS.nodes, ids: new Map(), active: new Set() };
  const keyOf = type => {
    if (!state.ids.has(type)) state.ids.set(type, `Input${state.ids.size + 1}`);
    return state.ids.get(type);
  };
  const bad = (type, detail) => ({ unsupported: `has the type \`${inputTypeName(checker, type)}\`, which has no input generator — ${detail}` });
  const unsupportedType = type => bad(type, "it is outside the generated input types");

  const fixedTuple = type => {
    if (!checker.isTupleType(type)) return null;
    const target = type.target ?? {};
    const flags = target.elementFlags ?? [];
    if (target.hasRestElement || flags.some(flag => flag & (ts.ElementFlags.Rest | ts.ElementFlags.Variadic)))
      return { unsupported: "rest and variadic tuple elements are not supported" };
    if (flags.some(flag => flag & ts.ElementFlags.Optional))
      return { unsupported: "optional tuple elements are not supported" };
    const elements = checker.getTypeArguments(type).slice(0, target.fixedLength ?? flags.length);
    if (elements.length !== flags.length || flags.some(flag => flag !== ts.ElementFlags.Required))
      return { unsupported: "this tuple shape is not supported yet" };
    return { elements };
  };

  const objectShapeProblem = type => {
    if (type.objectFlags & ts.ObjectFlags.Class) return "class instances have no plain-object input generator";
    if (type.objectFlags & (ts.ObjectFlags.Mapped | ts.ObjectFlags.ReverseMapped | ts.ObjectFlags.Tuple))
      return "mapped and tuple object types are not supported yet";
    if (type.objectFlags & ts.ObjectFlags.Reference) return "generic object references are not supported yet";
    if (checker.getIndexInfosOfType(type).length) return "an index signature makes the record shape unbounded";
    if (type.getCallSignatures().length || type.getConstructSignatures().length)
      return "function-valued object types are not supported yet";
    return null;
  };

  const intersectionProblem = type => {
    const members = [], seen = new Set();
    const flatten = part => {
      if (seen.has(part)) return;
      seen.add(part);
      if (part.isIntersection?.()) part.types.forEach(flatten);
      else members.push(part);
    };
    flatten(type);
    for (const member of members) {
      const name = inputTypeName(checker, member);
      if (member.isUnion?.() || !(member.flags & ts.TypeFlags.Object))
        return `intersection constituent \`${name}\` is not a plain object type`;
      const problem = objectShapeProblem(member);
      if (problem) return `intersection constituent \`${name}\` is unsupported: ${problem}`;
    }
    return null;
  };

  const describeRecord = (type, node, depth) => {
    const shapeProblem = objectShapeProblem(type);
    if (shapeProblem) return bad(type, shapeProblem);
    const properties = checker.getPropertiesOfType(type);
    if (properties.length > INPUT_TYPE_LIMITS.fields)
      return bad(type, `the record has more than ${INPUT_TYPE_LIMITS.fields} fields`);
    const key = keyOf(type);
    if (state.active.has(key)) return { kind: "recursive", lean: key };
    if (depth >= INPUT_TYPE_LIMITS.depth) return bad(type, `the record is nested beyond the depth bound of ${INPUT_TYPE_LIMITS.depth}`);
    state.active.add(key);
    try {
      const fields = [];
      for (const property of properties) {
        if (typeof property.name !== "string" || property.name.startsWith("__@"))
          return bad(type, "a symbol-keyed record field is not supported yet");
        const declaration = property.valueDeclaration ?? property.declarations?.[0] ?? node;
        const propertyType = checker.getTypeOfSymbolAtLocation(property, declaration);
        const described = describe(propertyType, declaration, depth + 1);
        if (described.unsupported)
          return bad(type, `field \`${property.name}\` ${described.unsupported}`);
        fields.push({ name: property.name, type: described,
          ...(property.flags & ts.SymbolFlags.Optional ? { omittable: true } : {}) });
      }
      return { kind: "record", lean: key, fields };
    } finally {
      state.active.delete(key);
    }
  };

  const describe = (type, node, depth = 0) => {
    if (state.nodes <= 0) return bad(type, `the type description is over the node budget of ${INPUT_TYPE_LIMITS.nodes}`);
    state.nodes -= 1;
    const flags = type.flags;
    if (flags & ts.TypeFlags.Any) return bad(type, "an unresolved or `any` type must not be widened");
    if (flags & ts.TypeFlags.Unknown) return bad(type, "`unknown` has no finite input domain description");
    if (flags & (ts.TypeFlags.Never | ts.TypeFlags.Void | ts.TypeFlags.ESSymbol | ts.TypeFlags.UniqueESSymbol))
      return unsupportedType(type);
    if (flags & ts.TypeFlags.TypeParameter) return bad(type, "a type parameter has no concrete input domain");
    if (flags & ts.TypeFlags.Undefined) return constantType("undefined");
    if (flags & ts.TypeFlags.Null) return constantType("null");
    if (flags & ts.TypeFlags.Number) return { kind: "number" };
    if (flags & ts.TypeFlags.BigInt) return { kind: "bigint" };
    if (flags & ts.TypeFlags.String) return { kind: "string" };
    if (flags & ts.TypeFlags.Boolean) return { kind: "boolean" };
    if (flags & ts.TypeFlags.StringLiteral) return constantType("string", type.value);
    if (flags & ts.TypeFlags.NumberLiteral) return constantType("number", type.value);
    if (flags & ts.TypeFlags.BooleanLiteral) return constantType("boolean", type.intrinsicName === "true");
    if (flags & ts.TypeFlags.BigIntLiteral) return constantType("bigint", type.value.negative ? `-${type.value.base10Value}` : type.value.base10Value);
    if (flags & ts.TypeFlags.TemplateLiteral) {
      if (type.types?.length === 1 && type.texts?.length === 2 && (type.types[0].flags & ts.TypeFlags.String))
        return { kind: "template", prefix: type.texts[0], suffix: type.texts[1] };
      return bad(type, "only one-string-hole template literal types are supported");
    }
    if (type.isUnion?.()) {
      const members = type.types;
      if (members.length > INPUT_TYPE_LIMITS.union)
        return bad(type, `the union has more than ${INPUT_TYPE_LIMITS.union} arms`);
      const nothing = member => member.flags & (ts.TypeFlags.Null | ts.TypeFlags.Undefined);
      const nullish = members.filter(nothing), rest = members.filter(member => !nothing(member));
      if (rest.length === 1 && nullish.length) {
        const inner = describe(rest[0], node, depth + 1);
        return inner.unsupported ? inner
          : { kind: "optional", nothing: nullish.some(member => member.flags & ts.TypeFlags.Null) ? "null" : "undefined",
            both: nullish.length > 1, inner };
      }
      const options = [];
      for (const member of members) {
        const described = describe(member, node, depth + 1);
        if (described.unsupported)
          return bad(type, `union arm \`${inputTypeName(checker, member)}\` ${described.unsupported}`);
        options.push(described);
      }
      return { kind: "union", options };
    }
    if (type.isIntersection?.()) {
      const problem = intersectionProblem(type);
      if (problem) return bad(type, problem);
      return describeRecord(type, node, depth);
    }
    if (checker.isArrayType(type)) {
      const [itemType] = checker.getTypeArguments(type);
      if (!itemType) return unsupportedType(type);
      const item = describe(itemType, node, depth + 1);
      return item.unsupported ? bad(type, `array item ${item.unsupported}`) : { kind: "array", item };
    }
    if (checker.isTupleType(type)) {
      const tuple = fixedTuple(type);
      if (tuple.unsupported) return bad(type, tuple.unsupported);
      const elements = [];
      for (const [index, elementType] of tuple.elements.entries()) {
        const described = describe(elementType, node, depth + 1);
        if (described.unsupported) return bad(type, `tuple element ${index} ${described.unsupported}`);
        elements.push(described);
      }
      return { kind: "tuple", elements };
    }
    if (flags & ts.TypeFlags.Object) return describeRecord(type, node, depth);
    return unsupportedType(type);
  };
  return { describe };
}

function exportParams(fn, checker = null) {
  const syntaxDescribe = t => {
    if (!t) return { unsupported: "has no type annotation" };
    if (t.kind === ts.SyntaxKind.NumberKeyword) return { kind: "number" };
    if (t.kind === ts.SyntaxKind.BooleanKeyword) return { kind: "boolean" };
    if (t.kind === ts.SyntaxKind.BigIntKeyword) return { kind: "bigint" };
    if (t.kind === ts.SyntaxKind.StringKeyword) return { kind: "string" };
    if (ts.isArrayTypeNode(t)) {
      const item = syntaxDescribe(t.elementType);
      return item.unsupported ? item : { kind: "array", item };
    }
    if (ts.isTupleTypeNode(t)) {
      const elements = t.elements.map(syntaxDescribe);
      return elements.some(element => element.unsupported) ? { unsupported: "has an unsupported tuple element type" } : { kind: "tuple", elements };
    }
    if (ts.isTypeOperatorNode(t) && ts.isArrayTypeNode(t.type)) {
      const item = syntaxDescribe(t.type.elementType);
      return item.unsupported ? item : { kind: "array", item };
    }
    if (ts.isTypeOperatorNode(t) && ts.isTupleTypeNode(t.type)) {
      const elements = t.type.elements.map(syntaxDescribe);
      return elements.some(element => element.unsupported) ? { unsupported: "has an unsupported tuple element type" } : { kind: "tuple", elements };
    }
    if (ts.isTypeReferenceNode(t) && ["Array", "ReadonlyArray"].includes(t.typeName.getText())
        && t.typeArguments?.length === 1) {
      const item = syntaxDescribe(t.typeArguments[0]);
      return item.unsupported ? item : { kind: "array", item };
    }
    if (ts.isUnionTypeNode(t)) {
      const nothing = x => (ts.isLiteralTypeNode(x) && x.literal.kind === ts.SyntaxKind.NullKeyword)
        || x.kind === ts.SyntaxKind.UndefinedKeyword
        || (ts.isTypeReferenceNode(x) && x.typeName.getText() === "undefined");
      const rest = t.types.filter(x => !nothing(x)), nullish = t.types.filter(nothing);
      if (rest.length === 1 && nullish.length) {
        const inner = syntaxDescribe(rest[0]);
        return inner.unsupported ? inner
          : { kind: "optional", nothing: nullish.some(ts.isLiteralTypeNode) ? "null" : "undefined", inner };
      }
    }
    return { unsupported: `has the type \`${t.getText()}\`, which has no input generator` };
  };
  const describer = checker && inputDescriber(checker);
  const describeParameter = p => {
    if (!p.type) return { unsupported: "has no type annotation" };
    if (describer) {
      try {
        const described = describer.describe(checker.getTypeAtLocation(p), p);
        const finite = described && finiteInhabitantProblem(described);
        if (finite) return { unsupported: finite };
        if (described) return described;
      } catch (error) {
        return { unsupported: `the type checker could not resolve its annotation: ${error?.message ?? error}` };
      }
    }
    return syntaxDescribe(p.type);
  };
  const params = [], problems = [];
  const publicNode = ts.isVariableDeclaration(fn.parent) && fn.parent.initializer === fn ? fn.parent : fn;
  const overloadedImplementation = ts.isFunctionDeclaration(fn) && fn.name
    && fn.getSourceFile().statements.some(s => s !== fn && ts.isFunctionDeclaration(s) && s.name?.text === fn.name.text);
  if (overloadedImplementation) problems.push("public overloads are not supported yet");
  let publicSignature = null;
  if (!problems.length && checker) {
    let callSignatures = [];
    try {
      callSignatures = checker.getTypeAtLocation(publicNode).getCallSignatures();
    } catch (error) {
      problems.push(`the type checker could not resolve the public callable signature: ${error?.message ?? error}`);
    }
    if (!problems.length && !callSignatures.length)
      problems.push("the public type exposes no callable signature");
    if (!problems.length && callSignatures.length > 1)
      problems.push(`public overloads are not supported yet (${callSignatures.length} callable signatures)`);
    if (!problems.length) [publicSignature] = callSignatures;
  }
  if (problems.length) return { params: null, problems };

  if (publicSignature?.thisParameter) {
    const receiver = publicSignature.thisParameter;
    const declaration = receiver.valueDeclaration ?? receiver.declarations?.[0] ?? publicNode;
    const receiverType = checker.getTypeOfSymbolAtLocation(receiver, declaration);
    if (!(receiverType.flags & ts.TypeFlags.Void)) {
      problems.push(`the public \`this\` receiver has the type \`${inputTypeName(checker, receiverType)}\`, which generated calls cannot supply`);
      return { params: null, problems };
    }
  }

  const syntaxParameters = [];
  if (!publicSignature) {
    for (const p of fn.parameters) {
      if (p.name?.getText() !== "this") { syntaxParameters.push(p); continue; }
      if (p.type?.kind !== ts.SyntaxKind.VoidKeyword)
        problems.push("the public `this` receiver is not void, which generated calls cannot supply");
    }
    if (problems.length) return { params: null, problems };
  }
  const parameterSpecs = publicSignature
    ? publicSignature.parameters.map(symbol => ({
        symbol,
        declaration: symbol.valueDeclaration ?? symbol.declarations?.[0],
      }))
    : syntaxParameters.map(declaration => ({ declaration }));

  parameterSpecs.forEach(({ symbol, declaration: p }, index) => {
    const label = p?.name?.getText() ?? symbol?.name ?? `parameter ${index + 1}`;
    if (!p) { problems.push(`parameter \`${label}\` has no public parameter declaration`); return; }
    if (p.dotDotDotToken) { problems.push(`parameter \`${label}\` is a rest parameter`); return; }
    if (!p.type) { problems.push(`parameter \`${label}\` has no type annotation`); return; }
    let described;
    if (publicSignature) {
      try {
        const type = checker.getTypeOfSymbolAtLocation(symbol, p);
        described = describer.describe(type, p);
        const finite = described && finiteInhabitantProblem(described);
        if (finite) described = { unsupported: finite };
      } catch (error) {
        described = { unsupported: `the type checker could not resolve its annotation: ${error?.message ?? error}` };
      }
    } else described = describeParameter(p);
    if (described.unsupported) { problems.push(`parameter \`${label}\` ${described.unsupported}`); return; }
    params.push(p.initializer && described.kind !== "optional"
      ? { kind: "optional", nothing: "undefined", inner: described } : described);
  });
  return { params: problems.length ? null : params, problems };
}

// Whether a value can be compared base-against-PR: JSON-comparable scalars,
// arrays and plain objects (Map/Set through their entries); a function, a class
// instance, a symbol or a cyclic structure has no comparison text. A value
// whose getters throw can't be compared either — and must not abort the run.
function comparableValue(v, seen = new Set()) {
  try {
    if (v === null || v === undefined) return true;
    if (["string", "number", "boolean", "bigint"].includes(typeof v)) return true;
    if (typeof v !== "object" || seen.has(v)) return false;
    seen.add(v);
    if (Array.isArray(v)) return v.every(x => comparableValue(x, seen));
    if (v instanceof Map) return [...v].every(([k, x]) => comparableValue(k, seen) && comparableValue(x, seen));
    if (v instanceof Set) return [...v].every(x => comparableValue(x, seen));
    if (Object.getPrototypeOf(v) !== Object.prototype) return false;
    return Object.values(v).every(x => comparableValue(x, seen));
  } catch { return false; }
}

// Sentinel for a Promise/Effect race that timed out — a legit `null` resolution
// must not read as a hang.
const neverSettled = Symbol("neverSettled");
// An Effect run's settled outcome for the equivalence comparison: the `Exit` the
// program ended in, printed the way `expectedExit` reads it.
const exitOutcome = ({ outcome, trace }, effectNs) => JSON.stringify({
  calls: trace.map(c => [c.id, c.args]),
  result: outcome.error !== undefined ? `rejected ${outcome.error?.name ?? "Error"}: ${outcome.error?.message ?? outcome.error}`
    : outcome.exit?._tag === "Success" ? `fulfilled ${text_(outcome.exit.value)}`
    : (() => {
        // A base on another `effect` version may lack these Cause helpers: print a
        // generic exit rather than throwing and losing the whole comparison.
        const found = effectNs.Cause?.findErrorOption?.(outcome.exit?.cause);
        if (found?._tag === "Some") return `failed ${found.value?._tag} ${text_(found.value)}`;
        const defect = effectNs.Cause?.findDefect?.(outcome.exit?.cause);
        if (defect?.success !== undefined) return `defect ${text_(defect.success)}`;
        return effectNs.Cause?.hasDies?.(outcome.exit?.cause) ? "defect" : `exit ${outcome.exit?._tag}`;
      })(),
});
// The refactor-equivalence check: for every PR target that the protected base already had,
// run the base version and the PR version on the same generated inputs. Each differing input
// is reported; a target the base cannot supply or run counts as uncompared (fail closed).
// With `broad`, every exported function of a module the pull request changed — directly
// or through a transitive import — that already existed on the base is compared the same
// way, including exports the translator refuses (input generation reads the TypeScript
// parameter types, never the Lean translation). A difference on those is reported as
// tested-on-generated-inputs, not proved; `budget` (seconds) bounds the whole run and
// `maxExports` the number of non-target exports compared.
export async function equivalence({ root, out, base, repository, baseRepository, signatures, files, imports = {}, cases = 200, effects = [], literals = {}, broad = true, broadOnly = false, budget = 90, maxExports = 50, basePackagesMissing = false, services = [], effectsUsed = {}, skip = [], replay = null, shrink = {} }) {
  // Only a real directory at that path is skipped: a symlink there could point
  // the skip at package code.
  skippedDirs = new Set([repository, baseRepository].filter(repo => repo && existsSync(repo)).flatMap(repo => {
    const real = realpathSync(repo);
    return skip.map(rel => join(real, rel)).filter(p => existsSync(p) && realpathSync(p) === p);
  }));
  const named = effects.filter(e => e.call.includes("::"));
  const names = named.map(e => e.call.split("::").at(-1));
  const ambiguous = new Set(names.filter((n, i) => names.indexOf(n) !== i));
  const usable = named.filter(e => !ambiguous.has(e.call.split("::").at(-1)));
  // Base side: which PR targets existed there — on the base source, not the base
  // manifest, so a first adoption compares too — and which file declares each.
  // Every terminal state is checkpointed before the expensive compile and input
  // phases. If the sandboxed process is killed during the optional export sweep,
  // the caller can still recover the required results that already completed;
  // a key absent from `completed` was only tentatively "same" and must not be
  // trusted as a comparison.
  const coverage = { exports: 0, compared: 0, skipped: 0 };
  const finished = new Set(), timings = {};
  const started = Date.now();
  let phase = "enumerate", phaseAt = started;
  const mark = next => {
    const now = Date.now();
    timings[phase] = Math.round((timings[phase] ?? 0) * 10 + (now - phaseAt) / 100) / 10;
    phase = next;
    phaseAt = now;
  };
  const store = {};
  let discoveryComplete = false;
  const persist = () => {
    // Partial caller discovery cannot establish that a new target is safe.
    if (!discoveryComplete) return;
    mkdirSync(out, { recursive: true });
    const payload = {
      equivalence: store, broad: coverage, completed: [...finished], discoveryComplete, phase, timings,
    };
    const file = join(out, "checkpoint.json"), temporary = join(out, "checkpoint.json.tmp");
    writeFileSync(temporary, JSON.stringify(payload));
    renameSync(temporary, file);
  };
  const results = new Proxy(store, {
    set(object, key, value) {
      object[key] = value;
      if (typeof key === "string" && value?.state !== "same") finished.add(key);
      persist();
      return true;
    },
    deleteProperty(object, key) {
      delete object[key];
      persist();
      return true;
    },
  });
  const wanted = {}, headNeeds = {}, compare = {};
  const policyRepo = baseRepository ?? base;
  if (!existsSync(policyRepo)) {
    // The base has neither the package nor the repository around it: every
    // target is new code and there is nothing to compare against.
    for (const target of Object.keys(signatures)) results[target] = { state: "new" };
    return { equivalence: results, broad: { exports: 0, compared: 0, skipped: 0 } };
  }
  const headOptions = sideOptions(policyRepo, base, repository ?? root, root);
  const headResolve = resolveIn(headOptions);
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
  const pending = [];  // non-isolatable callers reported only when the emit can't prove the move identical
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
        // A changed callee shows through an unchanged caller, but this one cannot
        // be isolated — report it unless the emitted modules prove the move kept
        // behaviour; an unchanged body only escapes while that proof can run.
        if (before.text === caller.text) { pending.push({ key, target, caller }); continue; }
        results[key] = { state: "uncomparable", for: target,
          reason: `${key} calls the new ${target}, but ` + (caller.kind !== "function"
            ? "is a class member — only top-level functions can be isolated"
            : "is outside the package — only callers inside it can be isolated") };
        continue;
      }
      // Every isolatable caller is compared, changed or not: a callee that changed
      // in the move shows through an unchanged caller, and that run is what proves
      // the extraction kept behaviour.
      results[key] = { state: "same", for: target };
      compare[key] = { file: caller.file, name: caller.name,
        params: paramKinds(caller.node), async: isAsyncFn(caller.node), exported: true };
      (wanted[caller.file] ??= []).push(caller.name);
      (headNeeds[caller.file] ??= []).push(caller.name);
    }
  }
  // The broad layer: every exported function of a module the pull request
  // changed — itself, or through a transitive import — that already existed on
  // the base. This is the report that catches an agent silently changing
  // behaviour while refactoring, before any proof is written: inputs are
  // generated from the TypeScript parameter types, so an export the translator
  // refuses is covered too. Broad entries never collide with the targets above:
  // a key already reported stays the target's or caller's.
  // Broad exports emit into their own modules (js-broad/js-broad-base): pulling
  // their needs into a target's module could make it unloadable in Node and
  // block a required comparison on an advisory export's dependencies.
  const broadBase = {}, broadHead = {};
  const packageChanged = dependenciesChanged(root, base, repository && realpathSync(repository),
    baseRepository && realpathSync(baseRepository));
  if (broad) {
    const changed = changedModules(base, root, packageChanged);
    const realRoot = realpathSync(root);
    const moduleFiles = sourceFiles(root).map(f => relative(realRoot, f))
      .filter(f => !TEST_FILE.test(f));
    const affected = affectedModules(root, base, changed, moduleFiles, headResolve);
    if (affected.size) {
      const inputTypes = inputTypeProgram(root, [...affected], headOptions);
      let capped = 0;
      for (const file of [...affected].sort()) {
        // A deleted module can start the propagation; only its surviving
        // importers have exports this sweep can inspect.
        let headText;
        try { headText = readFileSync(join(root, file), "utf8"); } catch { continue; }
        let source;
        try {
          source = inputTypes?.source(file) ?? ts.createSourceFile(file, headText,
            ts.ScriptTarget.ES2022, true, file.endsWith(".tsx") ? ts.ScriptKind.TSX : ts.ScriptKind.TS);
        } catch { continue; }
        const exported = exportedFunctions(source);
        const baseText = existsSync(join(base, file)) ? readFileSync(join(base, file), "utf8") : null;
        // An assignment whose target is exports.foo / exports["foo"] /
        // module.exports[.x] = — AST-based so a manifest.exports["."] property
        // on another object isn't mistaken for CommonJS.
        const cjs = text => {
          let found = false;
          const visit = n => {
            if (found) return;
            if (ts.isBinaryExpression(n) && n.operatorToken.kind === ts.SyntaxKind.EqualsToken
                && /^(exports\.|exports\[|module\.exports\b)/.test(n.left.getText())) found = true;
            ts.forEachChild(n, visit);
          };
          try { visit(ts.createSourceFile(file, text, ts.ScriptTarget.ES2022, true)); } catch { /* not CJS */ }
          return found;
        };
        // A CommonJS export is no ESM export — list it as not compared so a
        // changed .cjs helper can't slip under behavior: block. A new module
        // has no baseline to compare against, like a new ESM export.
        if (!exported.length && cjs(headText) && baseText !== null && cjs(baseText)) {
          coverage.exports += 1; coverage.skipped += 1;
          const key = `${file}::module.exports`;
          reported.set(key, join(realRoot, file));
          results[key] = { state: "skipped", broad: true, code: "behavior-uncomparable",
            reason: "a CommonJS export is outside the broad comparison for now" };
        }
        let baseSource;
        const basePath = join(base, file);
        try {
          baseSource = existsSync(basePath) && ts.createSourceFile(file, readFileSync(basePath, "utf8"),
            ts.ScriptTarget.ES2022, true);
        } catch { baseSource = null; }
        for (const { name, local, node } of exported) {
          const key = `${file}::${name}`;
          if (reported.has(key)) continue;
          const resolved = baseSource && baseExportLocal(baseSource, name, base, file);
          if (!resolved) continue; // a new export has nothing to compare with
          coverage.exports += 1;
          reported.set(key, join(realRoot, file));
          if (coverage.exports - coverage.skipped > maxExports) {
            coverage.skipped += 1; capped += 1;
            results[key] = { state: "skipped", broad: true, code: "behavior-cap",
              reason: `over the export cap of ${maxExports} functions` };
            continue;
          }
          if (isAsyncFn(node)) {
            coverage.skipped += 1;
            results[key] = { state: "skipped", broad: true, code: "behavior-uncomparable",
              reason: "an `async` function is outside the broad comparison for now" };
            continue;
          }
          const typed = inputTypes?.source(file) === source ? inputTypes.checker : null;
          const { params, problems } = exportParams(node, typed);
          if (problems.length) {
            coverage.skipped += 1;
            results[key] = { state: "skipped", broad: true, code: "behavior-generator",
              reason: `inputs can't be generated: ${problems[0]}` };
            continue;
          }
          results[key] = { state: "same", broad: true };
          // Each side looks up its own local name: `export {x as y}` emits `x`
          // as `__proofci_x`; a repointed alias — or a base that reached the
          // name through a re-export — compares the two public behaviours, not
          // the pull request's helper twice.
          compare[key] = { file, name: local, baseName: resolved.local,
            baseFile: resolved.file, local,
            params, async: false, exported: true, broad: true };
          (broadBase[resolved.file] ??= []).push(resolved.local);
          (broadHead[file] ??= []).push(local);
        }
      }
      // The list the caller reports if this process dies mid-run.
      mkdirSync(out, { recursive: true });
      writeFileSync(join(out, "broad.json"), JSON.stringify({ keys: Object.keys(results).filter(k => results[k].broad) }));
    }
  }
  if (broadOnly) {
    // The required phase runs as its own process. This sweep still receives the
    // target signatures so caller extraction and collision handling reserve the
    // same keys, but only advisory exports compile or execute here. Deleting the
    // required entries after reservation keeps them out of this process without
    // letting them re-enter the export sweep under a weaker broad label.
    pending.length = 0;
    for (const key of Object.keys(results)) if (!results[key].broad) delete results[key];
    for (const key of Object.keys(compare)) if (!compare[key].broad) delete compare[key];
    for (const needs of [wanted, headNeeds]) for (const key of Object.keys(needs)) delete needs[key];
  }
  const deadline = Date.now() + budget * 1000;
  let replayResult = null;
  const done = () => {
    // A broad export that compared clean has nothing to report.
    for (const [k, v] of Object.entries(results)) if (v.broad && v.state === "same") delete results[k];
    mark("done");
    timings.total = Math.round((Date.now() - started) / 100) / 10;
    return { equivalence: results, broad: coverage, timings, ...(replayResult ? { replay: replayResult } : {}) };
  };
  const unisolated = () => {
    for (const { key, target, caller } of pending)
      results[key] = { state: "uncomparable", for: target,
        reason: `${key} calls the new ${target}, but ` + (caller.kind !== "function"
          ? "is a class member — only top-level functions can be isolated"
          : "is outside the package — only callers inside it can be isolated") };
  };
  if (!Object.keys(wanted).length && !Object.keys(broadHead).length) { unisolated(); return done(); }
  // The translator's import map stands where it resolved; specifiers it could not are
  // filled under the same rules, and the files they lead to join the emitted set.
  const headImports = {};
  for (const [file, map] of Object.entries(imports)) headImports[file] = { ...map };
  const headDir = join(out, "js"), baseDir = join(out, "js-base");
  let headReasons = {}, baseReasons = {}, headWalk = { files: [] }, walk = { files: [] };
  if (Object.keys(wanted).length) {
    mark("compile-required");
    walk = walkModules(base, Object.keys(wanted), baseResolve);
    headWalk = walkModules(root, Object.keys(headNeeds), headResolve, headImports);
    headReasons = compile(root, [...new Set([...files, ...headWalk.files])], headImports, headDir, usable, headNeeds, serviceTags(services));
    baseReasons = compile(base, walk.files, walk.imports, baseDir, usable, wanted, serviceTags(services, walk.files));
  }
  // Broad exports emit separately, so a dependency only a broad export needs can
  // never stop a required target's module from loading. `imports` entries are
  // walk caches: the broad walk skips files the required walk already resolved,
  // so those join the emit set with the union of both walks' needed names —
  // otherwise a broad module could compare a stand-in stub against real base
  // code and report a false difference.
  const broadHeadDir = join(out, "js-broad"), broadBaseDir = join(out, "js-broad-base");
  let broadHeadReasons = {}, broadBaseReasons = {};
  if (Object.keys(broadHead).length) {
    mark("compile-broad");
    const mergeNeeds = (a, b) => {
      const merged = {};
      for (const m of [a, b]) for (const [f, ns] of Object.entries(m)) merged[f] = [...new Set([...(merged[f] ?? []), ...ns])];
      return merged;
    };
    const broadHeadWalk = walkModules(root, Object.keys(broadHead), headResolve, headImports);
    broadHeadReasons = compile(root, [...new Set([...files, ...headWalk.files, ...broadHeadWalk.files])], headImports, broadHeadDir, usable, mergeNeeds(headNeeds, broadHead), serviceTags(services));
    const broadWalk = walkModules(base, Object.keys(broadBase), baseResolve);
    const broadBaseFiles = [...new Set([...walk.files, ...broadWalk.files])];
    broadBaseReasons = compile(base, broadBaseFiles, broadWalk.imports, broadBaseDir, usable, mergeNeeds(wanted, broadBase), serviceTags(services, broadBaseFiles));
  }
  // Identical emitted modules prove the refactor kept behaviour; nothing else to run.
  const headEmitted = emitted(headDir), baseEmitted = emitted(baseDir);
  const broadHeadEmitted = emitted(broadHeadDir), broadBaseEmitted = emitted(broadBaseDir);
  const sameEmit = (a, b) => Object.keys(a).length === Object.keys(b).length
    && Object.entries(a).every(([f, t]) => b[f] === t);
  const emittedAny = Object.keys(headEmitted).length + Object.keys(broadHeadEmitted).length > 0;
  // Byte-identical output is proof only for comparisons whose own module graph
  // compiled. A failed dependency can make both sides omit the same module; that
  // absence is identical text, not evidence of identical behaviour.
  const blockedByCompileReason = Object.entries(compare).some(([key, signature]) => {
    const entry = results[key];
    const headReasonMap = entry?.broad ? broadHeadReasons : headReasons;
    const baseReasonMap = entry?.broad ? broadBaseReasons : baseReasons;
    return headReasonMap[signature.file] || baseReasonMap[signature.baseFile ?? signature.file];
  });
  if (!replay && emittedAny && !packageChanged && !basePackagesMissing && !blockedByCompileReason
    && sameEmit(headEmitted, baseEmitted) && sameEmit(broadHeadEmitted, broadBaseEmitted)) {
    // Identical emitted modules prove the refactor kept behaviour: every broad
    // export still standing counted as compared.
    coverage.compared += Object.values(results).filter(v => v.broad && v.state === "same").length;
    discoveryComplete = true;
    for (const key of Object.keys(compare)) finished.add(key);
    persist();
    return done();
  }
  unisolated();
  discoveryComplete = true;
  mark("compare");
  persist();
  let seed = 1, lastBase, lastHead;
  let sharedEffectNs, baseEffectNs, sharedBN, baseBN;
  const emittedCache = new Map(); // dir -> its emitted modules, for moved-tag lookups
  for (const [target, signature] of Object.entries(compare)) {
    const entry = results[target];
    if (!entry || entry.state === "new") continue;
    if (Date.now() > deadline) {
      // The budget ran out: a target stays fail-closed, a broad export is only
      // reported as not compared.
      if (entry.broad) coverage.skipped += 1;
      results[target] = entry.broad
        ? { state: "skipped", broad: true, code: "behavior-budget", reason: "ran out of the comparison time budget" }
        : { state: "uncomparable", for: entry.for, reason: `${target} ran out of the comparison time budget` };
      continue;
    }
    // A comparison the run can't perform still fails closed for a target; a
    // broad export is listed as not compared instead.
    const uncompared = reason => {
      if (entry.broad) coverage.skipped += 1;
      return entry.broad
        ? { state: "skipped", broad: true, code: "behavior-uncomparable", reason }
        : { state: "uncomparable", reason };
    };
    const baseFile = signature.baseFile ?? signature.file;
    const headReason = (entry.broad ? broadHeadReasons : headReasons)[signature.file];
    const baseReason = (entry.broad ? broadBaseReasons : baseReasons)[baseFile];
    if (headReason) { results[target] = uncompared(`${target}: ${headReason}`); continue; }
    if (baseReason) { results[target] = uncompared(`${target} on the base: ${baseReason}`); continue; }
    // The pull request changed dependencies, or a side could not install them:
    // an export whose module got a stand-in for a package import compares
    // stub-against-real or stub-against-stub — neither proves behaviour kept or
    // changed, so the run says it could not compare.
    const headModules = entry.broad ? broadHeadEmitted : headEmitted;
    const baseModules = entry.broad ? broadBaseEmitted : baseEmitted;
    if ((packageChanged || basePackagesMissing)
      && ((headModules[module_(signature.file)] ?? "").includes("__stand_in_")
        || (baseModules[module_(baseFile)] ?? "").includes("__stand_in_"))) {
      results[target] = uncompared("the pull request changed dependencies, and the installed version isn't available to compare");
      continue;
    }
    const [headLoaded, baseLoaded] = await Promise.all([
      loadModule(out, join(entry.broad ? broadHeadDir : headDir, module_(signature.file)))
        .catch(error => `the pull request's module could not be run: ${error?.message ?? error}`),
      loadModule(out, join(entry.broad ? broadBaseDir : baseDir, module_(baseFile)))
        .catch(error => `the base module could not be run: ${error?.message ?? error}`),
    ]);
    if (typeof headLoaded === "string") { results[target] = uncompared(`${target}: ${headLoaded}`); continue; }
    if (typeof baseLoaded === "string") { results[target] = uncompared(`${target}: ${baseLoaded}`); continue; }
    // A name the file lacked a public export for went out under `__proofci_<name>`;
    // prefer it so an export alias can't point the lookup at a different local.
    // Each side uses its own local name (`baseName` for the base's): a repointed
    // `export {x as y}` compares the two public behaviours.
    const headFn = headLoaded[`__proofci_${signature.name}`] ?? headLoaded[signature.name];
    const baseFn = baseLoaded[`__proofci_${signature.baseName ?? signature.name}`]
      ?? baseLoaded[signature.baseName ?? signature.name];
    if (typeof headFn !== "function" || typeof baseFn !== "function") {
      results[target] = uncompared(`${target} no longer exposes a callable function`);
      continue;
    }
    if (signature.async && ambiguous.size) { results[target] = { state: "uncomparable", reason: `${target}: two effects have the same function name` }; continue; }
    // A base whose own packages failed to install cannot be trusted under the head's:
    // an upgrade the pull request also made would compare the same version twice.
    // Package-free targets still compare under the head's mounts.
    if (basePackagesMissing) {
      const specMaps = walkModules(base, [signature.file], baseResolve).imports;
      const packaged = Object.values(specMaps).some(map => map && Object.keys(map)
        .some(spec => !spec.startsWith(".") && !spec.startsWith("/") && !spec.startsWith("node:")));
      if (packaged) {
        results[target] = { state: "uncomparable", reason: `${target}: the base's dependencies could not be installed` };
        continue;
      }
    }
    // An `Effect`-returning function is compared on its `Exit`, like the Lean comparison —
    // the unrun `Effect` object two versions return would compare equal whatever it does.
    // Callers of a new target carry no result kind, so `sharedEffectNs` is resolved for
    // every async run and `isEffect` decides per returned value.
    sharedEffectNs ??= await effectModule(root).catch(() => null);
    // The base's `effect` may be a different version: its `isEffect` recognises the
    // objects the base builds — the head's module would take them for unrun values.
    baseEffectNs ??= await effectModule(base).catch(() => null);
    const effectNs = sharedEffectNs;
    // Decimals are materialized as each side's real `bignumber.js`, like
    // `effect` above — raw strings would throw the same missing-method error
    // on both versions and hide a change in decimal arithmetic.
    // Only decimal *inputs* need the package on each side: a decimal result
    // arrives as the `BigNumber` the function itself built, so a base without
    // `bignumber.js` installed still compares (and any real difference shows).
    const usesDec = signature.params.some(p => JSON.stringify(p).includes("\"kind\":\"decimal\""));
    sharedBN ??= await bignumberModule(root).catch(() => null);
    baseBN ??= await bignumberModule(base).catch(() => null);
    if (usesDec && (!sharedBN || !baseBN)) {
      results[target] = uncompared(`${target}: the \`bignumber.js\` package could not be loaded`);
      continue;
    }
    if (describesOption(signature.params)) {
      results[target] = uncompared(`${target}: an \`effect\` \`Option\` input is not compared across versions yet`);
      continue;
    }
    const argV = BN => (v, i) => BN ? materialize(BN, signature.params[i], v) : v;
    if (signature.result?.kind === "effect" && (!effectNs || !baseEffectNs)) {
      results[target] = { state: "uncomparable", reason: `${target}: the \`effect\` package could not be loaded` };
      continue;
    }
    const finite = signature.params.map(finiteInhabitantProblem).find(Boolean);
    if (finite) {
      results[target] = uncompared(`${target}: inputs can't be generated: ${finite}`);
      continue;
    }
    const value = generator(seed++, literals[target] ?? {}, false, entry.broad);
    const differences = [], evidence = [];
    const replaying = replay?.target === target;
    let count = 0;
    let attempted = 0;
    let uncomparableSeen = false;
    let timeoutStreak = 0;
    const evaluateInputs = async (inputs, caseSeed, replayScripts = null) => {
      let headText, baseText, baseRun, headRun;
      let effectTimedOut = false;
      if (signature.async) {
        // The effect world is a process-global stand-in; the two runs must not overlap.
        // Services each side's world provides: identical missing-service defects would
        // compare equal whatever the code after the lookup changed. Only the services
        // this target actually looks up matter — a tag nothing calls here can't hide
        // a regression, and one a side lacks must not gate an unrelated target.
        const usedEffects = new Set(effectsUsed[target] ?? []);
        // Each side gets every service it can provide — a base that kept a lookup the
        // pull request removed must still run.
        const needed = services.filter(svc => usedEffects.has(svc.id));
        const tagClasses = async dir => {
          // A tag that moved files between base and pull request keeps its name: look
          // it up wherever this side's emitted modules export it, not only at the
          // path the manifest names.
          if (!emittedCache.has(dir)) emittedCache.set(dir, emitted(dir));
          const emittedModules = emittedCache.get(dir);
          return await Promise.all(services.map(async svc => {
            const [file, tag] = svc.service.split("::");
            let mod = await loadModule(out, join(dir, module_(file))).catch(() => null);
            let tagClass = tagClassOf(mod, tag);
            if (!tagClass) {
              for (const [f, text] of Object.entries(emittedModules)) {
                if (f === module_(file)) continue;
                // Only a module that could export the tag is imported — an unrelated
                // module's own import-time work must not reach this comparison.
                if (!text.includes(tag)) continue;
                const other = await loadModule(out, join(dir, f)).catch(() => null);
                tagClass = tagClassOf(other, tag);
                if (tagClass) break;
              }
            }
            return { ...svc, tag, tagClass };
          }));
        };
        const baseServices = services.length ? await tagClasses(entry.broad ? broadBaseDir : baseDir) : [];
        const headServices = services.length ? await tagClasses(entry.broad ? broadHeadDir : headDir) : [];
        // Only the pull request's own side must supply what its target looks up: a
        // service the base lacks is itself the difference (the base dies at the
        // lookup, as it really would), not a comparison that can't run.
        const headMissing = needed.some(svc => !headServices.find(p => p.id === svc.id)?.tagClass);
        if (headMissing) return { headMissing };
        baseRun = await runAsync(baseFn, structuredClone(inputs).map(argV(baseBN)), effects, caseSeed, true, baseEffectNs, baseServices,
          replayScripts?.base ?? null);
        headRun = await runAsync(headFn, structuredClone(inputs).map(argV(sharedBN)), effects, caseSeed, true, effectNs, headServices,
          replayScripts?.head ?? null);
        baseText = baseRun.outcome.exit !== undefined ? exitOutcome(baseRun, baseEffectNs) : asyncOutcome(baseRun);
        headText = headRun.outcome.exit !== undefined ? exitOutcome(headRun, effectNs) : asyncOutcome(headRun);
      } else {
        // A caller can return a promise without `async` on its signature: settle it,
        // or the two handles compare equal whatever they resolve to.
        lastBase = lastHead = undefined;
        const outcome = async (fn, set, ns) => {
          try {
            const v = fn(...structuredClone(inputs).map(argV(fn === baseFn ? baseBN : sharedBN)));
            // An Effect is compared on its Exit, like an effect target — the unrun
            // object two versions return compares equal whatever the program does.
            if (ns?.Effect?.isEffect?.(v)) {
              // An Effect that never settles must not hang the run: the raw
              // object goes to the comparability check, which lists the export
              // as not compared.
              const exit = await Promise.race([
                ns.Effect.runPromiseExit(v),
                new Promise(done => setTimeout(() => done(null), 5000)),
              ]);
              if (exit === null) { effectTimedOut = true; set(v); return "uncomparable"; }
              // A Success value is what a caller's consumers receive — compare
              // it structurally like any other return so an uncomparable payload
              // (a callback, a class instance) can't print `undefined` twice and
              // pass as equal.
              if (exit._tag === "Success") set(exit.value);
              return exitOutcome({ outcome: { exit }, trace: [] }, ns);
            }
            // A promise reports `resolved` — wrapping a value changes what the caller's
            // consumers receive even when it settles to the same result. One that never
            // settles must not hang the run: the promise itself goes to the
            // comparability check, which can't compare it.
            if (v?.then) {
              const settled = await Promise.race([
                v,
                new Promise(done => setTimeout(() => done(neverSettled), 5000)),
              ]);
              if (settled === neverSettled) { effectTimedOut = true; set(v); return "uncomparable"; }
              set(settled);
              return `resolved ${text_(settled)}`;
            }
            set(v);
            return `returned ${text_(v)}`;
          }
          catch (error) { return `threw ${error?.name ?? "Error"}: ${error?.message ?? error}`; }
        };
        baseText = await outcome(baseFn, v => { lastBase = v; }, baseEffectNs);
        headText = await outcome(headFn, v => { lastHead = v; }, effectNs);
      }
      // A broad export whose return can't be compared (a function, a class
      // instance) can't be told apart — whether the texts match or not — when
      // the outcomes are the same kind (both `returned`, both `fulfilled`).
      // That input is dropped from the comparison; a different kind (a success
      // next to a failure) or a later comparable pair still proves a change.
      const uncomparablePair = Boolean(entry.broad && !signature.async
        && (!comparableValue(lastHead) || !comparableValue(lastBase))
        && baseText.split(" ")[0] === headText.split(" ")[0]);
      return { baseText, headText, baseRun, headRun, effectTimedOut, uncomparablePair };
    };
    const verdictFor = comparison => {
      if (!comparison || comparison.headMissing || comparison.effectTimedOut || comparison.uncomparablePair)
        return { differs: false, class: "evaluation-error" };
      const differs = comparison.baseText !== comparison.headText;
      return {
        differs,
        class: differs ? outcomeFailureClass(comparison.baseText, comparison.headText) : "same",
        baseText: comparison.baseText, headText: comparison.headText,
        baseRun: comparison.baseRun, headRun: comparison.headRun,
      };
    };
    // Boundary inputs first: a change that only differs at an edge (a `0` where the
    // old guard was falsy) must not depend on the generator drawing it.
    const inputs_ = replaying ? [] : [...edgeInputs(signature.params, value)];
    for (let index = 0; index < (replaying ? 1 : cases + inputs_.length); index += 1) {
      // A broad function gets the time that is left; a target always runs.
      if (entry.broad && Date.now() > deadline) {
        // A difference already found keeps its evidence; only a clean run so
        // far is reported as skipped.
        if (!count) {
          coverage.skipped += 1;
          results[target] = { state: "skipped", broad: true, code: "behavior-budget",
            reason: "ran out of the comparison time budget" };
        }
        break;
      }
      const inputs = replaying ? replay.input.map(decodeValue)
        : index < inputs_.length ? inputs_[index] : signature.params.map(value);
      attempted += 1;
      const caseSeed = seed * 1000 + index;
      const comparison = await evaluateInputs(inputs, caseSeed,
        replaying ? { base: replay.baseTrace, head: replay.headTrace } : null);
      if (comparison.headMissing) {
        results[target] = uncompared(`${target}: a declared service's tag class could not be loaded`);
        continue;
      }
      const { baseText, headText, baseRun, headRun } = comparison;
      // An Effect that never settled can't be compared: identical "uncomparable"
      // texts must not pass a required target as equal.
      if (comparison.effectTimedOut) {
        // A broad export drops the timed-out input and keeps testing — a
        // later input can still prove a change. Inputs that keep timing out
        // (a zero-argument export always pending) end the export's run early
        // so they can't starve the exports still waiting: the export is
        // listed as not compared. A required target that never settles is
        // fail-closed: its run cannot be trusted.
        if (entry.broad) {
          timeoutStreak += 1;
          uncomparableSeen = true;
          // An export with no parameters gets the same input every time, so a
          // third timeout proves the rest and ends the run early — an
          // always-pending zero-arg export can't starve the ones still
          // waiting. Parametrized exports keep testing: a different input can
          // still settle and prove a change, and the deadline bounds the rest.
          if (timeoutStreak >= 3 && !signature.params.length) break;
          continue;
        }
        if (!count) results[target] = uncompared(`${target}: the returned Effect did not settle`);
        break;
      } else if (entry.broad && !signature.async) timeoutStreak = 0;
      if (comparison.uncomparablePair) { uncomparableSeen = true; continue; }
      if (replaying) {
        replayResult = {
          target, input: replay.input, inputText: show(inputs), reproduced: baseText !== headText,
          baseOutcome: baseText, headOutcome: headText,
          expectedBaseOutcome: replay.expected?.base, expectedHeadOutcome: replay.expected?.head,
          outcomeMatchesRecord: baseText === replay.expected?.base && headText === replay.expected?.head,
          traceMatchesRecord: !signature.async || Boolean(baseRun?.traceMatches && headRun?.traceMatches),
        };
      }
      if (baseText === headText) continue;
      count += 1;
      let reportInputs = inputs, reportBaseText = baseText, reportHeadText = headText;
      let reportBaseRun = baseRun, reportHeadRun = headRun, minimization = null;
      if (!evidence.length && !replaying && (shrink.maxSteps ?? 40) > 0) {
        const failureClass = outcomeFailureClass(baseText, headText);
        const remainingMs = Math.max(0, deadline - Date.now());
        let minimized = null, minimizationError = null;
        try {
          minimized = await minimizeCounterexample({
            params: signature.params,
            inputs,
            failureClass,
            maxSteps: shrink.maxSteps ?? 40,
            timeoutMs: Math.min(shrink.timeoutMs ?? 1000, entry.broad ? 250 : 1000, remainingMs),
            waveSize: shrink.waveSize ?? 32,
            evaluate: async candidate => verdictFor(await evaluateInputs(candidate, caseSeed)),
          });
        } catch (error) {
          minimizationError = error instanceof Error ? error.message : String(error);
        }
        minimization = {
          minimized: minimized?.minimized === true,
          shrink_steps: minimized?.steps ?? 0,
          failure_class: failureClass,
          ...(minimized?.timed_out ? { timed_out: true } : {}),
          ...(minimized?.exhausted ? { budget_exhausted: true } : {}),
          ...(minimizationError ? { evaluation_error: minimizationError.slice(0, 300) } : {}),
          ...(minimized?.minimized ? (() => {
            const originalArgs = inputs.map(encodeValue);
            const originalText = show(inputs);
            return {
              ...(JSON.stringify(originalArgs).length <= 2000 ? { original_args: originalArgs } : {}),
              original_input_text: originalText.length <= 500 ? originalText : `${originalText.slice(0, 497)}...`,
            };
          })() : {}),
        };
        if (minimized?.minimized) {
          reportInputs = minimized.inputs;
          reportBaseText = minimized.verdict.baseText ?? baseText;
          reportHeadText = minimized.verdict.headText ?? headText;
          reportBaseRun = minimized.verdict.baseRun ?? baseRun;
          reportHeadRun = minimized.verdict.headRun ?? headRun;
        }
      }
      if (differences.length < 5) differences.push(`${target}(${reportInputs.map(text_).join(", ")}) — base ${reportBaseText}, pull request ${reportHeadText}`);
      if (!evidence.length) {
        evidence.push({
          input: reportInputs.map(encodeValue), inputText: show(reportInputs), signature,
          baseOutcome: reportBaseText, headOutcome: reportHeadText,
          ...(minimization ? { minimization } : {}),
          ...(signature.async && reportBaseRun && reportHeadRun ? { baseTrace: encodeTrace(reportBaseRun.trace), headTrace: encodeTrace(reportHeadRun.trace) } : {}),
        });
      }
    }
    // Every input pair was a same-kind outcome with a return the run can't
    // compare: the export is listed as not compared rather than trusted on
    // text alone.
    if (results[target] === entry && !count && uncomparableSeen) {
      coverage.skipped += 1;
      results[target] = { state: "skipped", broad: true, code: "behavior-uncomparable",
        reason: "the return value can't be compared (a function or a class instance)" };
    }
    if (results[target] === entry) {
      if (count) {
        if (entry.broad) coverage.compared += 1;
        results[target] = { state: "differ", count, differences, evidence, for: entry.for,
          broad: entry.broad || undefined, tested: attempted };
      } else if (entry.broad) coverage.compared += 1;
    }
    // A terminal failure was already checkpointed by the assignment above. A
    // clean comparison leaves the original `same` object in place, so mark that
    // completion explicitly; without this a killed process could mistake a
    // merely pending target for a proved-clean one.
    finished.add(target);
    persist();
  }
  return done();
}

if (process.argv[1]?.endsWith("differential.mjs")) {
  const config = JSON.parse(readFileSync(process.argv[2], "utf8"));
  const run = config.base === undefined ? differential : equivalence;
  console.log(JSON.stringify(await run(config)));
}
