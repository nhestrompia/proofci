// Exact reduced copy of ProofCI's deterministic bigint generator for one bigint parameter.
// Source semantics: typescript/differential.mjs generator(), pooled(), number(), EDGES.
const MAX = Number.MAX_SAFE_INTEGER;
const EDGES = [0, 1, -1, 2, -2, 3, 7, 10, -10, 100, 500, 1000, 9999, 10000, 10001, 94906265, 94906266, 2 ** 31, 2 ** 32, 2 ** 52, MAX - 1, MAX, -MAX];
function generator(seed) {
  let state = seed >>> 0;
  const next = () => {
    state = (state + 0x6d2b79f5) >>> 0;
    let t = state;
    t = Math.imul(t ^ (t >>> 15), t | 1);
    t ^= t + Math.imul(t ^ (t >>> 7), t | 61);
    return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
  };
  const pick = xs => xs[Math.floor(next() * xs.length)];
  const number = () => {
    const shape = next();
    if (shape < 0.45) return Math.floor(next() * 2001) - 1000;
    if (shape < 0.75) return pick(EDGES);
    if (shape < 0.9) return Math.floor(next() * 200000001) - 100000000;
    return Math.floor((next() - 0.5) * 2 * MAX);
  };
  const pool = new Map();
  const pooled = (type, make) => {
    const key = type.kind;
    const seen = pool.get(key) ?? [];
    if (seen.length && next() < 0.4) return pick(seen);
    const made = make();
    seen.push(made);
    pool.set(key, seen);
    return made;
  };
  return type => type.kind === "bigint" ? pooled(type, () => BigInt(number()) * (next() < 0.2 ? 1000000007n : 1n)) : undefined;
}
export function corpus(seed, cases = 200) {
  const value = generator(seed);
  return [0n, 1n, -1n, ...Array.from({ length: cases }, () => value({ kind: "bigint" }))];
}
if (process.argv[1].endsWith('gen_corpus.mjs')) {
  const values = corpus(Number(process.argv[2] ?? 1), Number(process.argv[3] ?? 200));
  console.log(JSON.stringify(values.map(String)));
}
