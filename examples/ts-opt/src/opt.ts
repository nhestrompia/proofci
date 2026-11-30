export interface D2C { c: number }
export interface D2B { b?: D2C | null }
export interface D2A { a?: D2B | null }

export interface L4 { d: number }
export interface L3 { c?: L4 | null }
export interface L2 { b?: L3 | null }
export interface L1 { a?: L2 | null }

export interface F5 { e: number }
export interface F4 { d?: F5 | null }
export interface F3 { c?: F4 | null }
export interface F2 { b?: F3 | null }
export interface F1 { a?: F2 | null }

/** Two `?.` links: `o.a?.b?.c`. */
export function deep2(o: D2A): number {
  return o.a?.b?.c ?? 0;
}

/** Three `?.` links through locals. */
export function deep3(o: L1): number {
  return o.a?.b?.c?.d ?? 0;
}

/** Four `?.` links: `o.a?.b?.c?.d?.e`. */
export function deep4(o: F1): number {
  return o.a?.b?.c?.d?.e ?? 0;
}

/** `??` fallback chains over a stored optional. */
export function fallback(o: L1, d: number): number {
  const v = o.a?.b?.c?.d;
  return v ?? d ?? 0;
}

/** An optional match inside a `for...of` body. */
export function inLoop(os: L1[]): number {
  let t = 0;
  for (const o of os) {
    if (o.a?.b?.c) t += 1;
  }
  return t;
}
