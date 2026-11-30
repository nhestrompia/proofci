/** A fee, capped at the maximum. */
export function fee(amount: number): number {
  return Math.min(amount, 500);
}
