import BigNumber from "bignumber.js"

/** The wrappers medusa's `@medusajs/utils` puts over `bignumber.js`. */
class MathBN {
  static add(a: BigNumber, b: BigNumber): BigNumber { return a.plus(b) }
  static sub(a: BigNumber, b: BigNumber): BigNumber { return a.minus(b) }
  static mult(a: BigNumber, b: BigNumber): BigNumber { return a.times(b) }
  static div(a: BigNumber, b: BigNumber): BigNumber { return a.div(b) }
}

/** The cart line total: unit price times quantity, rounded half-up to cents. */
export function lineTotal(price: BigNumber, quantity: BigNumber): BigNumber {
  return MathBN.mult(price, quantity).decimalPlaces(2, BigNumber.ROUND_HALF_UP)
}

/** Tax on a discounted amount: the discount comes off first, tax is charged on
    what is left, and the tax itself is rounded half-up to cents — the shape
    medusa's cart totals use. */
export function taxOnDiscounted(amount: BigNumber, discountPct: BigNumber, taxPct: BigNumber): BigNumber {
  const hundred = new BigNumber(100)
  const discounted = MathBN.mult(amount, MathBN.div(MathBN.sub(hundred, discountPct), hundred))
  return MathBN.div(MathBN.mult(discounted, taxPct), hundred).decimalPlaces(2, BigNumber.ROUND_HALF_UP)
}

/** Split `total` into `parts` shares, floored to cents: `parts - 1` equal
    `share`s plus a `last` holding the remainder, so the parts sum exactly to
    `total`. */
export function splitAmount(total: BigNumber, parts: BigNumber): BigNumber[] {
  const share = MathBN.div(total, parts).decimalPlaces(2, BigNumber.ROUND_FLOOR)
  const last = MathBN.sub(total, MathBN.mult(share, MathBN.sub(parts, new BigNumber(1))))
  return [share, last]
}
