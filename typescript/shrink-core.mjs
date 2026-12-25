// Type-aware deterministic counterexample shrinking, with the small value
// codec it needs. This module deliberately stays free of the TypeScript
// compiler: the sandboxed shrink controller imports it once per wave, while
// differential.mjs uses the same implementation for behaviour equivalence.

export const collectInputGraph = type => {
  const defs = new Map(), refs = new Set(), seen = new Set();
  const walk = item => {
    if (!item || typeof item !== "object" || seen.has(item)) return;
    seen.add(item);
    switch (item.kind) {
      case "recursive": refs.add(item.lean); break;
      case "record":
        if (item.lean) defs.set(item.lean, item);
        item.fields.forEach(f => walk(f.type));
        break;
      case "tagged":
        if (item.lean) defs.set(item.lean, item);
        item.variants.forEach(v => v.fields.forEach(f => walk(f.type)));
        break;
      case "union": item.options.forEach(walk); break;
      case "array": case "set": walk(item.item); break;
      case "optional": walk(item.inner); break;
      case "map": walk(item.key); walk(item.value); break;
      case "dict": walk(item.value); break;
    }
  };
  walk(type);
  return { defs, refs };
};

export const constantValue = type => {
  if (type.of === "undefined") return undefined;
  if (type.of === "null") return null;
  if (type.of === "bigint") return BigInt(type.value);
  return type.value;
};

const PROTO = new Set(["__proto__", "__class", "constructor", "hasOwnProperty", "isPrototypeOf", "propertyIsEnumerable",
  "toLocaleString", "toString", "valueOf", "__defineGetter__", "__defineSetter__", "__lookupGetter__", "__lookupSetter__"]);
// The keys `Js.keyOk` allows in a record of dynamic keys.
export const keyOk = k => k !== "" && /^[\x00-\x7f]*$/.test(k) && !/^[0-9]+$/.test(k) && !PROTO.has(k);

// The kind is report-controlled when replaying. Never index the whole
// global object with it: only the error constructors the generator itself
// uses are legitimate evidence.
const ERROR_CONSTRUCTORS = { Error, TypeError, RangeError };
export const makeError = (kind, message) => {
  const Constructor = Object.hasOwn(ERROR_CONSTRUCTORS, kind) ? ERROR_CONSTRUCTORS[kind] : Error;
  const error = new Constructor(message);
  if (!Object.hasOwn(ERROR_CONSTRUCTORS, kind)) error.name = String(kind);
  return error;
};

export const show = (value, seen = new Set()) => {
  if (value === undefined) return "undefined";
  const exotic = exoticName(value);
  if (exotic !== undefined) return `<${exotic}>`;
  if (typeof value === "bigint") return `${value}n`;
  if (typeof value === "number") {
    if (Number.isNaN(value)) return "NaN";
    if (value === Infinity) return "Infinity";
    if (value === -Infinity) return "-Infinity";
    if (Object.is(value, -0)) return "-0";
    return JSON.stringify(value);
  }
  if (value === null || typeof value !== "object") return JSON.stringify(value);
  if (seen.has(value)) return "<cycle>";
  seen.add(value);
  try {
    if (value instanceof Error) return show({ name: value.name, message: value.message }, seen);
    if (Array.isArray(value)) return `[${value.map(item => show(item, seen)).join(",")}]`;
    if (value instanceof Map) return show([...value], seen);
    if (value instanceof Set) return show([...value], seen);
    return `{${Object.entries(value).map(([key, item]) => `${JSON.stringify(key)}:${show(item, seen)}`).join(",")}}`;
  } finally { seen.delete(value); }
};

// A JSON-safe, self-describing copy of a generated input or effect answer. The
// report carries this as data; a replay decodes it back inside the sandbox.
// Type tags keep `undefined`, bigint, NaN/infinities, -0, Map and Set exact,
// which JSON itself cannot represent.
// `unknown` parameters. The translator reads one only through `typeof`,
// `instanceof` a class in UNKNOWN_CLASSES, and comparisons with `null` or
// `undefined`, so the Lean `Js.Unknown` keeps just the `typeof` result and the
// classes below. Generated inputs come from UNKNOWN_POOL: every `typeof` result
// and an instance of every class, plus the shapes that tell `instanceof Object`
// and `typeof` apart (a null-prototype object, an object that inherits from
// `Function.prototype`). Values JSON can't carry are remembered by pool name, so
// a report replays them and a run passes each call a fresh one.
export const UNKNOWN_CLASSES = Object.freeze([
  "Object", "Function", "Array", "Date", "RegExp", "Error", "TypeError", "RangeError",
  "Map", "Set", "WeakMap", "WeakSet", "Promise", "ArrayBuffer", "DataView",
  "Int8Array", "Uint8Array", "Uint8ClampedArray", "Int16Array", "Uint16Array",
  "Int32Array", "Uint32Array", "Float32Array", "Float64Array", "BigInt64Array", "BigUint64Array",
  "Boolean", "Number", "String",
]);
const PLAIN_UNKNOWNS = {
  undefined: () => undefined, null: () => null, true: () => true, false: () => false,
  zero: () => 0, half: () => 1.5, nan: () => NaN, empty: () => "", text: () => "a",
  bigint: () => 1n, object: () => ({}), array: () => [],
};
const EXOTIC_UNKNOWNS = {
  symbol: () => Symbol("s"), arrow: () => () => 0, function: () => function f() { return 0; },
  class: () => class K {}, instance: () => new (class K {})(), nullProto: () => Object.create(null),
  functionProto: () => Object.create(Function.prototype),
  date: () => new Date(0), regexp: () => /a/, error: () => new Error("e"), typeError: () => new TypeError("e"),
  rangeError: () => new RangeError("e"), map: () => new Map(), set: () => new Set(), weakMap: () => new WeakMap(),
  weakSet: () => new WeakSet(), promise: () => Promise.resolve(0), arrayBuffer: () => new ArrayBuffer(2),
  dataView: () => new DataView(new ArrayBuffer(2)), int8Array: () => new Int8Array(1), uint8Array: () => new Uint8Array(1),
  uint8ClampedArray: () => new Uint8ClampedArray(1), int16Array: () => new Int16Array(1), uint16Array: () => new Uint16Array(1),
  int32Array: () => new Int32Array(1), uint32Array: () => new Uint32Array(1), float32Array: () => new Float32Array(1),
  float64Array: () => new Float64Array(1), bigInt64Array: () => new BigInt64Array(1), bigUint64Array: () => new BigUint64Array(1),
  boolean: () => new Boolean(false), number: () => new Number(0), string: () => new String(""),
};
export const UNKNOWN_POOL = Object.freeze([...Object.keys(PLAIN_UNKNOWNS), ...Object.keys(EXOTIC_UNKNOWNS)]);
const exotics = new WeakMap();
// A fresh value for a pool name; exotic ones are remembered so they encode by name.
export const unknownValue = poolName => {
  if (Object.prototype.hasOwnProperty.call(PLAIN_UNKNOWNS, poolName)) return PLAIN_UNKNOWNS[poolName]();
  if (!Object.prototype.hasOwnProperty.call(EXOTIC_UNKNOWNS, poolName)) throw new Error(`no \`unknown\` value named ${poolName}`);
  const value = EXOTIC_UNKNOWNS[poolName]();
  exotics.set(value, poolName);
  return value;
};
const exoticName = value => (value !== null && (typeof value === "object" || typeof value === "function" || typeof value === "symbol"))
  ? exotics.get(value) : undefined;
// A copy for one call: a pool value is made afresh, anything else is cloned.
export const cloneInput = value => {
  const exotic = exoticName(value);
  return exotic === undefined ? structuredClone(value) : unknownValue(exotic);
};
// The Lean `Js.Unknown` for a JavaScript value: what `typeof` says, and for
// an object or function the classes of UNKNOWN_CLASSES it is an instance of.
export const unknownTerm = value => {
  if (value === undefined) return "Js.Unknown.undef";
  if (value === null) return "Js.Unknown.null";
  const primitive = { boolean: "bool", number: "num", bigint: "big", string: "str", symbol: "sym" }[typeof value];
  if (primitive) return `Js.Unknown.${primitive}`;
  const classes = UNKNOWN_CLASSES.filter(name => value instanceof globalThis[name]);
  return `(Js.Unknown.${typeof value === "function" ? "fn" : "obj"} [${classes.map(c => JSON.stringify(c)).join(", ")}])`;
};

const PROOFCI_VALUE = "__proofciValue";
export const encodeValue = value => {
  if (value === undefined) return { [PROOFCI_VALUE]: "undefined" };
  const exotic = exoticName(value);
  if (exotic !== undefined) return { [PROOFCI_VALUE]: "unknown", value: exotic };
  if (typeof value === "bigint") return { [PROOFCI_VALUE]: "bigint", value: String(value) };
  if (typeof value === "number") {
    if (Object.is(value, -0)) return { [PROOFCI_VALUE]: "number", value: "-0" };
    if (!Number.isFinite(value)) return { [PROOFCI_VALUE]: "number", value: String(value) };
    return value;
  }
  if (value === null || typeof value !== "object") return value;
  if (value instanceof Error) return { [PROOFCI_VALUE]: "error", value: [value.name, value.message] };
  if (value._isBigNumber === true) return { [PROOFCI_VALUE]: "decimal", value: value.toString() };
  if (Array.isArray(value)) return value.map(encodeValue);
  if (value instanceof Map) return { [PROOFCI_VALUE]: "map", value: [...value].map(([k, v]) => [encodeValue(k), encodeValue(v)]) };
  if (value instanceof Set) return { [PROOFCI_VALUE]: "set", value: [...value].map(encodeValue) };
  // Ordinary objects are entry lists, never key/value objects: a legitimate
  // input can itself contain `__proofciValue`, `__proto__`, `constructor`, or
  // another object-system key, and the encoding must not change its prototype
  // or mistake that data for one of the tags above.
  return {
    [PROOFCI_VALUE]: "object",
    value: Object.entries(value).map(([key, item]) => [key, encodeValue(item)]),
  };
};
const malformedEncoded = () => { throw new Error("malformed encoded replay value"); };
export const decodeValue = value => {
  if (Array.isArray(value)) return value.map(decodeValue);
  if (value === null || typeof value !== "object") return value;
  if (!Object.prototype.hasOwnProperty.call(value, PROOFCI_VALUE)) {
    // Compatibility with reports written before ordinary objects gained the
    // explicit "object" tag. Object.fromEntries keeps `__proto__` as data.
    return Object.fromEntries(Object.entries(value).map(([key, item]) => [key, decodeValue(item)]));
  }
  const tag = value[PROOFCI_VALUE];
  if (tag === "undefined") {
    if (Object.keys(value).length !== 1) malformedEncoded();
    return undefined;
  }
  if (Object.keys(value).length !== 2 || !Object.prototype.hasOwnProperty.call(value, "value")) malformedEncoded();
  if (tag === "bigint") return BigInt(value.value);
  if (tag === "number") {
    if (!["-0", "NaN", "Infinity", "-Infinity"].includes(value.value)) malformedEncoded();
    return value.value === "-0" ? -0 : Number(value.value);
  }
  // A decimal is replayed as its literal string and materialized from the
  // parameter type below, exactly like generated decimal inputs.
  if (tag === "decimal") return value.value;
  if (tag === "unknown") {
    if (!Object.prototype.hasOwnProperty.call(EXOTIC_UNKNOWNS, value.value)) malformedEncoded();
    return unknownValue(value.value);
  }
  if (tag === "map") return new Map(value.value.map(([k, v]) => [decodeValue(k), decodeValue(v)]));
  if (tag === "set") return new Set(value.value.map(decodeValue));
  if (tag === "error") {
    if (!Array.isArray(value.value) || value.value.length !== 2 || value.value.some(v => typeof v !== "string")) malformedEncoded();
    return makeError(value.value[0], value.value[1]);
  }
  if (tag === "object") return Object.fromEntries(value.value.map(([key, item]) => [key, decodeValue(item)]));
  malformedEncoded();
};
// Structural equality over the exact values JSON encoding can carry. `Object.is`
// keeps NaN and the sign of zero distinct; Map/Set iteration order and object
// key order are observable JavaScript behaviour, so they count too.
export const sameValue = (a, b, depth = 0) => {
  if (Object.is(a, b)) return true;
  if (depth > 40 || a === null || b === null || typeof a !== "object" || typeof b !== "object") return false;
  if (a instanceof Error || b instanceof Error) {
    return a instanceof Error && b instanceof Error && a.name === b.name && a.message === b.message;
  }
  if (Array.isArray(a) || Array.isArray(b)) {
    return Array.isArray(a) && Array.isArray(b) && a.length === b.length
      && a.every((item, index) => sameValue(item, b[index], depth + 1));
  }
  if (a instanceof Map || b instanceof Map) {
    if (!(a instanceof Map) || !(b instanceof Map) || a.size !== b.size) return false;
    const aa = [...a], bb = [...b];
    return aa.length === bb.length && aa.every(([key, item], index) =>
      sameValue(key, bb[index][0], depth + 1) && sameValue(item, bb[index][1], depth + 1));
  }
  if (a instanceof Set || b instanceof Set) {
    if (!(a instanceof Set) || !(b instanceof Set) || a.size !== b.size) return false;
    const aa = [...a], bb = [...b];
    return aa.length === bb.length && aa.every((item, index) => sameValue(item, bb[index], depth + 1));
  }
  const ak = Object.keys(a), bk = Object.keys(b);
  return ak.length === bk.length && ak.every((key, index) => key === bk[index] && sameValue(a[key], b[key], depth + 1));
};

const valueKey = value => {
  try { return JSON.stringify(encodeValue(value)); } catch { return show(value); }
};
const tupleKey = inputs => {
  try { return JSON.stringify(inputs.map(encodeValue)); } catch { return show(inputs); }
};

const inputDefs = types => {
  const defs = new Map();
  for (const type of types) for (const [key, definition] of collectInputGraph(type).defs) defs.set(key, definition);
  return defs;
};

export function validValue(type, value, defs = collectInputGraph(type).defs, depth = 0) {
  if (!type || depth > 80) return false;
  switch (type.kind) {
    case "number": case "generic": return Number.isSafeInteger(value);
    case "double": return typeof value === "number";
    case "boolean": return typeof value === "boolean";
    case "bigint": return typeof value === "bigint";
    case "string": return typeof value === "string";
    case "decimal": return typeof value === "string" && /^-?\d+(?:\.\d+)?$/.test(value);
    case "void": return value === undefined;
    case "unknown": return true;
    case "constant": return sameValue(constantValue(type), value);
    case "template": return typeof value === "string" && value.length >= type.prefix.length + type.suffix.length && value.startsWith(type.prefix) && value.endsWith(type.suffix);
    case "enum": return type.tags.some(tag => tag.tag === value);
    case "error": return value instanceof Error;
    case "handle": return Number.isSafeInteger(value?.__proofciHandle);
    case "optional": {
      const none = type.both ? value === null || value === undefined : value === (type.nothing === "null" ? null : undefined);
      return none || validValue(type.inner, value, defs, depth + 1);
    }
    case "recursive": {
      const definition = defs.get(type.lean);
      return Boolean(definition) && validValue(definition, value, defs, depth + 1);
    }
    case "union": return type.options.some(option => validValue(option, value, defs, depth + 1));
    case "array": return Array.isArray(value) && value.every(item => validValue(type.item, item, defs, depth + 1));
    case "set": return value instanceof Set && [...value].every(item => validValue(type.item, item, defs, depth + 1));
    case "map": return value instanceof Map && [...value].every(([key, item]) =>
      validValue(type.key, key, defs, depth + 1) && validValue(type.value, item, defs, depth + 1));
    case "dict": {
      if (typeof value !== "object" || value === null || Array.isArray(value) || Object.getPrototypeOf(value) !== Object.prototype) return false;
      return Object.keys(value).length === Reflect.ownKeys(value).length
        && Object.entries(value).every(([key, item]) => keyOk(key) && validValue(type.value, item, defs, depth + 1));
    }
    case "record": {
      if (typeof value !== "object" || value === null || Array.isArray(value)) return false;
      const allowed = new Set(type.fields.map(f => f.name));
      return Object.keys(value).every(key => allowed.has(key))
        && type.fields.every(field => {
          const present = Object.prototype.hasOwnProperty.call(value, field.name);
          return present ? validValue(field.type, value[field.name], defs, depth + 1) : Boolean(field.omittable);
        });
    }
    case "tagged": {
      if (typeof value !== "object" || value === null || Array.isArray(value)) return false;
      const variant = type.variants.find(item => item.tag === value.kind);
      if (!variant) return false;
      const allowed = new Set(["kind", ...variant.fields.map(f => f.name)]);
      return Object.keys(value).every(key => allowed.has(key))
        && variant.fields.every(field => Object.prototype.hasOwnProperty.call(value, field.name)
          && validValue(field.type, value[field.name], defs, depth + 1));
    }
    default: return false;
  }
}

function* shrinkValue(type, value, defs = collectInputGraph(type).defs, depth = 0) {
  if (!type || depth > 30 || !validValue(type, value, defs)) return;
  const emitted = new Set();
  const offer = function* (candidate) {
    if (!validValue(type, candidate, defs)) return;
    const key = valueKey(candidate);
    if (key === valueKey(value) || emitted.has(key)) return;
    emitted.add(key);
    yield candidate;
  };
  const inner = (innerType, innerValue) => shrinkValue(innerType, innerValue, defs, depth + 1);
  switch (type.kind) {
    case "boolean":
      if (value === true) yield* offer(false);
      return;
    case "string": {
      yield* offer("");
      if (value.length) {
        yield* offer("a");
        yield* offer("0");
      }
      if (value.length > 1) {
        const half = Math.floor(value.length / 2);
        yield* offer(value.slice(0, half));
        yield* offer(value.slice(half));
        for (const size of [...new Set([Math.ceil(value.length / 2), Math.ceil(value.length / 4), 1])]) {
          for (let start = 0; start < value.length; start += size)
            yield* offer(value.slice(0, start) + value.slice(start + size));
        }
        for (let index = 0; index < value.length; index += 1) yield* offer(value[index]);
        for (let index = 0; index < value.length; index += 1) {
          for (const replacement of ["a", "0"]) {
            if (value[index] !== replacement)
              yield* offer(value.slice(0, index) + replacement + value.slice(index + 1));
          }
        }
      }
      return;
    }
    case "decimal": {
      yield* offer("0");
      yield* offer("1");
      yield* offer("-1");
      if (/^-?\d+$/.test(value)) {
        const n = BigInt(value);
        if (n !== 0n) yield* offer(String(n / 2n));
      }
      return;
    }
    case "template": {
      const middle = value.slice(type.prefix.length, value.length - type.suffix.length);
      for (const shrunk of shrinkValue({ kind: "string" }, middle, defs, depth + 1))
        yield* offer(type.prefix + shrunk + type.suffix);
      return;
    }
    case "optional": {
      const preferred = type.nothing === "null" ? null : undefined;
      yield* offer(preferred);
      if (type.both) yield* offer(preferred === null ? undefined : null);
      const none = type.both ? value === null || value === undefined : value === (type.nothing === "null" ? null : undefined);
      if (!none) for (const shrunk of inner(type.inner, value)) yield* offer(shrunk);
      return;
    }
    case "array": {
      yield* offer([]);
      if (value.length > 1) {
        for (const item of value) yield* offer([item]);
        for (const size of [...new Set([Math.ceil(value.length / 2), Math.ceil(value.length / 4), 1])]) {
          for (let start = 0; start < value.length; start += size) {
            const candidate = [...value.slice(0, start), ...value.slice(start + size)];
            if (candidate.length !== value.length) yield* offer(candidate);
          }
        }
      }
      for (let index = 0; index < value.length; index += 1) {
        for (const shrunk of inner(type.item, value[index])) {
          const candidate = value.slice();
          candidate[index] = shrunk;
          yield* offer(candidate);
        }
      }
      return;
    }
    case "set": {
      yield* offer(new Set());
      const items = [...value];
      if (items.length > 1) {
        for (const item of items) yield* offer(new Set([item]));
        for (let index = 0; index < items.length; index += 1) yield* offer(new Set(items.filter((_, i) => i !== index)));
      }
      for (let index = 0; index < items.length; index += 1) {
        for (const shrunk of inner(type.item, items[index])) {
          const copy = items.slice();
          copy[index] = shrunk;
          yield* offer(new Set(copy));
        }
      }
      return;
    }
    case "map": {
      yield* offer(new Map());
      const entries = [...value];
      for (let index = 0; index < entries.length; index += 1) yield* offer(new Map(entries.filter((_, i) => i !== index)));
      for (let index = 0; index < entries.length; index += 1) {
        const [key, item] = entries[index];
        for (const shrunk of inner(type.value, item)) {
          const copy = entries.slice();
          copy[index] = [key, shrunk];
          yield* offer(new Map(copy));
        }
      }
      return;
    }
    case "dict": {
      const entries = Object.entries(value);
      yield* offer({});
      for (let index = 0; index < entries.length; index += 1)
        yield* offer(Object.fromEntries(entries.filter((_, i) => i !== index)));
      for (let index = 0; index < entries.length; index += 1) {
        const [key, item] = entries[index];
        for (const replacement of ["a", "x", key.slice(0, 1)]) {
          if (replacement && replacement !== key && keyOk(replacement) && !entries.some(([other], i) => i !== index && other === replacement)) {
            yield* offer(Object.fromEntries(entries.map(([other, itemValue], i) => [i === index ? replacement : other, itemValue])));
          }
        }
        for (const shrunk of inner(type.value, item)) {
          const copy = entries.slice();
          copy[index] = [key, shrunk];
          yield* offer(Object.fromEntries(copy));
        }
      }
      return;
    }
    case "record": {
      for (const field of type.fields) {
        const present = Object.prototype.hasOwnProperty.call(value, field.name);
        if (present && field.omittable) {
          const candidate = { ...value };
          delete candidate[field.name];
          yield* offer(candidate);
        }
        if (!present) continue;
        for (const shrunk of inner(field.type, value[field.name])) yield* offer({ ...value, [field.name]: shrunk });
      }
      return;
    }
    case "tagged": {
      const variant = type.variants.find(item => item.tag === value.kind);
      if (!variant) return;
      for (const field of variant.fields) {
        for (const shrunk of inner(field.type, value[field.name])) yield* offer({ ...value, kind: variant.tag, [field.name]: shrunk });
      }
      return;
    }
    case "union": {
      const option = type.options.find(item => validValue(item, value, defs));
      if (option) for (const shrunk of inner(option, value)) yield* offer(shrunk);
      return;
    }
    case "recursive": {
      const definition = defs.get(type.lean);
      if (definition) for (const shrunk of inner(definition, value)) yield* offer(shrunk);
      return;
    }
    case "error": {
      for (const message of shrinkValue({ kind: "string" }, value.message, defs, depth + 1))
        yield* offer(makeError(value.name, message));
      return;
    }
    default: return;
  }
}

function* shrinkTupleCandidates(params, inputs, defs) {
  for (let index = 0; index < params.length; index += 1) {
    for (const shrunk of shrinkValue(params[index], inputs[index], defs)) {
      const candidate = inputs.slice();
      candidate[index] = shrunk;
      yield candidate;
    }
  }
}

const getPath = (value, path) => path.reduce((current, part) => current?.[part], value);
const setPath = (value, path, replacement) => {
  if (!path.length) return replacement;
  const [part, ...rest] = path;
  if (Array.isArray(value)) {
    const copy = value.slice();
    copy[part] = setPath(copy[part], rest, replacement);
    return copy;
  }
  return { ...value, [part]: setPath(value?.[part], rest, replacement) };
};

function collectNumericLeaves(type, value, defs, path = [], out = [], depth = 0) {
  if (!type || depth > 40) return out;
  switch (type.kind) {
    case "number": case "double": case "bigint": case "generic":
      out.push({ path, kind: type.kind === "generic" ? "number" : type.kind });
      return out;
    case "array":
      value.forEach((item, index) => collectNumericLeaves(type.item, item, defs, [...path, index], out, depth + 1));
      return out;
    case "record":
      for (const field of type.fields) if (Object.prototype.hasOwnProperty.call(value, field.name))
        collectNumericLeaves(field.type, value[field.name], defs, [...path, field.name], out, depth + 1);
      return out;
    case "tagged": {
      const variant = type.variants.find(item => item.tag === value?.kind);
      for (const field of variant?.fields ?? []) collectNumericLeaves(field.type, value[field.name], defs, [...path, field.name], out, depth + 1);
      return out;
    }
    case "dict":
      for (const [key, item] of Object.entries(value)) collectNumericLeaves(type.value, item, defs, [...path, key], out, depth + 1);
      return out;
    case "optional":
      if (value !== null && value !== undefined) collectNumericLeaves(type.inner, value, defs, path, out, depth + 1);
      return out;
    case "union": {
      const option = type.options.find(item => validValue(item, value, defs));
      if (option) collectNumericLeaves(option, value, defs, path, out, depth + 1);
      return out;
    }
    case "recursive": {
      const definition = defs.get(type.lean);
      if (definition) collectNumericLeaves(definition, value, defs, path, out, depth + 1);
      return out;
    }
    default: return out;
  }
}

const outcomeInfo = text => {
  if (typeof text !== "string") return { kind: "unknown", body: "", traced: false, calls: null };
  try {
    const parsed = JSON.parse(text);
    if (parsed && typeof parsed.result === "string") {
      const inner = outcomeInfo(parsed.result);
      return { ...inner, traced: Array.isArray(parsed.calls), calls: JSON.stringify(parsed.calls ?? null) };
    }
  } catch { }
  const space = text.indexOf(" ");
  return {
    kind: space === -1 ? text : text.slice(0, space),
    body: space === -1 ? "" : text.slice(space + 1),
    traced: false,
    calls: null,
  };
};

export function outcomeFailureClass(baseOutcome, headOutcome) {
  if (baseOutcome === headOutcome) return "same";
  const names = { returned: "return", threw: "throw", resolved: "resolve", fulfilled: "fulfill", rejected: "reject", failed: "effect-failure" };
  const base = outcomeInfo(baseOutcome), head = outcomeInfo(headOutcome);
  const a = names[base.kind] ?? base.kind, b = names[head.kind] ?? head.kind;
  if (a !== b) return `${a}-vs-${b}`;
  if (base.traced || head.traced) {
    const sameResult = base.body === head.body;
    const sameTrace = base.traced === head.traced && base.calls === head.calls;
    if (sameResult && !sameTrace) return "trace-mismatch";
    if (!sameResult && !sameTrace) return "value-and-trace-mismatch";
  }
  return a === "return" || a === "resolve" || a === "fulfill" ? "value-mismatch" : `${a}-mismatch`;
}

export async function minimizeCounterexample({ params, inputs, evaluate, evaluateBatch = null, failureClass, maxSteps = 40, timeoutMs = 1000, waveSize = 32, initialSteps = 0, evaluationCache = null }) {
  const defs = inputDefs(params);
  const started = Date.now();
  let best = inputs.map(item => cloneInput(item));
  let bestVerdict = { differs: true, class: failureClass };
  let steps = initialSteps;
  const cache = evaluationCache ?? new Map();
  const keyOf = tuple => tupleKey(tuple);
  const accepts = verdict => verdict?.differs === true && (verdict.class ?? verdict.failureClass) === failureClass;
  const expired = () => timeoutMs !== null && Date.now() - started >= timeoutMs;
  const remaining = () => Math.max(0, maxSteps - steps);
  const normalize = raw => typeof raw === "boolean"
    ? { differs: raw, class: raw ? failureClass : "same" }
    : { differs: raw?.differs === true, class: raw?.class ?? raw?.failureClass ?? "same", ...raw };
  const noteEvaluation = (tuple, verdict) => {
    cache.set(keyOf(tuple), verdict);
    return verdict;
  };
  const evaluateOne = async tuple => {
    const key = keyOf(tuple);
    if (cache.has(key)) return cache.get(key);
    if (!params.every((type, index) => validValue(type, tuple[index], defs)) || steps >= maxSteps || expired())
      return noteEvaluation(tuple, { differs: false, class: "evaluation-error" });
    steps += 1;
    try {
      return noteEvaluation(tuple, normalize(await evaluate(tuple.map(item => cloneInput(item)))));
    } catch (error) {
      return noteEvaluation(tuple, { differs: false, class: "evaluation-error", error });
    }
  };
  const evaluateWave = async wave => {
    if (evaluateBatch) {
      const seen = new Set();
      const pending = [];
      for (const tuple of wave) {
        const key = keyOf(tuple);
        if (!cache.has(key) && !seen.has(key)) {
          seen.add(key);
          pending.push(tuple);
        }
      }
      if (expired()) pending.length = 0;
      else if (steps + pending.length > maxSteps) pending.length = Math.min(pending.length, remaining());
      if (pending.length) {
        steps += pending.length;
        try {
          const answers = await evaluateBatch(pending.map(tuple => tuple.map(item => cloneInput(item))));
          pending.forEach((tuple, index) => noteEvaluation(tuple, normalize(answers?.[index])));
        } catch (error) {
          pending.forEach(tuple => noteEvaluation(tuple, { differs: false, class: "evaluation-error", error }));
        }
      }
      return wave.map(tuple => ({ tuple, verdict: cache.get(keyOf(tuple)) }));
    }
    const answers = [];
    for (const tuple of wave) {
      const verdict = await evaluateOne(tuple);
      answers.push({ tuple, verdict });
      if (accepts(verdict)) break;
    }
    return answers;
  };
  const tryTuple = async tuple => {
    const verdict = await evaluateOne(tuple);
    if (accepts(verdict)) {
      best = tuple.map(item => cloneInput(item));
      bestVerdict = verdict;
      return true;
    }
    return false;
  };
  const acceptEvaluated = ({ tuple, verdict }) => {
    best = tuple.map(item => cloneInput(item));
    bestVerdict = verdict;
    return true;
  };
  const evaluateIndependent = async tuples => {
    if (!tuples.length) return { accepted: null, answers: [] };
    const answers = await evaluateWave(tuples);
    return { accepted: answers.find(({ verdict }) => accepts(verdict)) ?? null, answers };
  };
  const structuralPhase = async () => {
    let progress = false;
    let iterator = shrinkTupleCandidates(params, best, defs);
    let exhausted = false;
    for (;;) {
      if (!remaining() || expired()) return progress;
      const currentKey = keyOf(best);
      const wave = [];
      const cap = Math.min(waveSize, Math.max(1, remaining()));
      while (wave.length < cap && !exhausted) {
        const next = iterator.next();
        if (next.done) {
          exhausted = true;
          break;
        }
        if (keyOf(next.value) !== currentKey) wave.push(next.value);
      }
      if (!wave.length) {
        if (exhausted) return progress;
        continue;
      }
      const answers = await evaluateWave(wave);
      const accepted = answers.find(({ verdict }) => accepts(verdict));
      if (accepted) {
        best = accepted.tuple.map(item => cloneInput(item));
        bestVerdict = accepted.verdict;
        progress = true;
        iterator = shrinkTupleCandidates(params, best, defs);
        exhausted = false;
      } else if (exhausted) {
        return progress;
      }
    }
  };
  const leafValue = (parameter, path) => getPath(best[parameter], path);
  const replaceLeaf = (parameter, path, replacement) => {
    const tuple = best.slice();
    tuple[parameter] = setPath(tuple[parameter], path, replacement);
    return tuple;
  };
  const refineIntegerLeaf = async (parameter, path, bigint) => {
    let current = leafValue(parameter, path);
    const zero = bigint ? 0n : 0;
    const one = bigint ? 1n : 1;
    if (current === zero) {
      if (bigint || !Object.is(current, -0)) return false;
      return tryTuple(replaceLeaf(parameter, path, 0));
    }
    const before = keyOf(best);
    const distinct = values => {
      const seen = new Set(), out = [];
      for (const value of values) {
        const key = String(value);
        if (value !== current && !seen.has(key)) {
          seen.add(key);
          out.push(value);
        }
      }
      return out;
    };
    const negativeNow = value => value < (bigint ? 0n : 0);
    const magnitude = value => negativeNow(value) ? -value : value;
    const simpleValues = distinct([zero, one, -one,
      ...(negativeNow(current) ? [magnitude(current)] : [])]);
    if (simpleValues.length) {
      const tuples = simpleValues.map(value => replaceLeaf(parameter, path, value));
      if (evaluateBatch) {
        const { accepted } = await evaluateIndependent(tuples);
        if (accepted) {
          acceptEvaluated(accepted);
          return keyOf(best) !== before;
        }
      } else {
        for (const tuple of tuples) if (await tryTuple(tuple)) return keyOf(best) !== before;
      }
    }
    current = leafValue(parameter, path);
    if (current === zero) return keyOf(best) !== before;
    const negative = negativeNow(current);
    const sign = negative ? (bigint ? -1n : -1) : (bigint ? 1n : 1);
    let low = bigint ? 0n : 0;
    let high = magnitude(current);
    const probes = width => {
      const count = Math.max(1, Math.min(evaluateBatch ? 4 : 1, remaining()));
      const values = [];
      if (bigint) {
        if (width <= BigInt(count)) {
          for (let value = low + 1n; value < high; value += 1n) values.push(value);
        } else {
          for (let index = 1; index <= count; index += 1)
            values.push(low + ((high - low) * BigInt(index)) / BigInt(count + 1));
        }
      } else if (width <= count) {
        for (let value = low + 1; value < high; value += 1) values.push(value);
      } else {
        for (let index = 1; index <= count; index += 1)
          values.push(low + Math.floor(((high - low) * index) / (count + 1)));
      }
      return [...new Set(values)].filter(value => value > low && value < high)
        .sort((a, b) => bigint ? (a < b ? -1 : a > b ? 1 : 0) : a - b);
    };
    while ((bigint ? high - low > 1n : high - low > 1) && remaining() && !expired()) {
      const choices = probes(bigint ? high - low - 1n : high - low - 1);
      if (!choices.length) break;
      const tuples = choices.map(value => replaceLeaf(parameter, path, bigint ? sign * value : sign * value));
      const { accepted } = await evaluateIndependent(tuples);
      if (!accepted) {
        low = choices.at(-1);
        continue;
      }
      const index = tuples.findIndex(tuple => tupleKey(tuple) === tupleKey(accepted.tuple));
      acceptEvaluated(accepted);
      high = choices[index];
      if (index > 0) low = choices[index - 1];
    }
    return keyOf(best) !== before;
  };
  const refineDoubleLeaf = async (parameter, path) => {
    const before = keyOf(best);
    let current = leafValue(parameter, path);
    for (const simple of [0, 1, -1, Number.isFinite(current) ? Math.trunc(current) : current]) {
      if (!Object.is(simple, current) && await tryTuple(replaceLeaf(parameter, path, simple))) return true;
      current = leafValue(parameter, path);
    }
    if (!Number.isFinite(current) || current === 0) return keyOf(best) !== before;
    if (current < 0 && await tryTuple(replaceLeaf(parameter, path, -current))) return true;
    current = leafValue(parameter, path);
    const sign = current < 0 ? -1 : 1;
    let low = 0, high = Math.abs(current);
    for (let iteration = 0; iteration < 24 && remaining() && !expired(); iteration += 1) {
      const middle = low + (high - low) / 2;
      if (middle === low || middle === high) break;
      if (await tryTuple(replaceLeaf(parameter, path, sign * middle))) high = middle; else low = middle;
    }
    return keyOf(best) !== before;
  };
  const numericPhase = async () => {
    let progress = false;
    for (let parameter = 0; parameter < params.length; parameter += 1) {
      const leaves = collectNumericLeaves(params[parameter], best[parameter], defs);
      for (const leaf of leaves) {
        if (!remaining() || expired()) return progress;
        const before = keyOf(best);
        if (leaf.kind === "double") await refineDoubleLeaf(parameter, leaf.path);
        else await refineIntegerLeaf(parameter, leaf.path, leaf.kind === "bigint");
        progress ||= keyOf(best) !== before;
      }
    }
    return progress;
  };
  let progress = true;
  while (progress && remaining() && !expired()) {
    progress = await structuralPhase();
    progress = await numericPhase() || progress;
  }
  return {
    inputs: best,
    minimized: keyOf(best) !== keyOf(inputs),
    steps,
    failure_class: failureClass,
    timed_out: expired(),
    exhausted: !remaining(),
    verdict: bestVerdict,
  };
}
