/** Splitting and re-joining with the same separator gives the original string. */
export function rejoin(s: string): string {
  return s.split(",").join(",");
}

/** The first `n` characters of `s`. */
export function take(s: string, n: number): string {
  return s.slice(0, n);
}

/** Adds `tax` to every price. */
export function addTax(prices: number[], tax: number): number[] {
  return prices.map((p) => p + tax);
}

/** Trims every tag and drops the empty ones. */
export function parseTags(input: string): string[] {
  const parts = input.split(",");
  const trimmed = parts.map((p) => p.trim());
  return trimmed.filter((t) => t.length > 0);
}
