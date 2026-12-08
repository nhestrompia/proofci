// Shared rendering of JavaScript values in the exact format `Dyn.report` prints.
// Both the random spike differential and the opt-in union pilot use it, so a
// comparison cannot drift because the two sides spell NaN, strings or objects differently.
export function bits(x) { const b = new DataView(new ArrayBuffer(8)); b.setFloat64(0, x); return b.getBigUint64(0); }
export function show(x, d = 50) {
  if (d === 0) return "?";
  if (x === undefined) return "undefined";
  if (x === null) return "null";
  if (typeof x === "boolean") return String(x);
  if (typeof x === "function") return "fn";
  if (typeof x === "number") return Number.isNaN(x) ? "NaN" : `#${bits(x)}`;
  if (typeof x === "bigint") return `${x}n`;
  if (typeof x === "string") return `s[${[...Array(x.length).keys()].map((i) => x.charCodeAt(i)).join(",")}]`;
  if (Array.isArray(x)) return `[${x.map((y) => show(y, d - 1)).join(",")}]`;
  return `{${Object.keys(x).sort().map((k) => `${k}:${show(x[k], d - 1)}`).join(",")}}`;
}
