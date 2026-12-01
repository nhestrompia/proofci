# ts-money — exact-decimal money code (`bignumber.js` / `MathBN`)

Three functions in the style of medusa's totals and tax code, over exact
decimals (`Js.Dec`, arbitrary-precision `bignumber.js` values):

- `lineTotal` — `price × quantity`, `decimalPlaces(2, ROUND_HALF_UP)`.
- `taxOnDiscounted` — tax on a discounted amount, rounded half-up to cents.
- `splitAmount` — splits a total across `parts` items so the parts sum exactly
  to the total (a floored share, with `last` carrying the remainder).

`proofci/Contract.lean` pins the rounding (`Js.Dec.roundQuot` under
`Js.RMode.halfUp`, not "within half a cent") and the exact conservation
(`share × (parts − 1) + last = total`); `proofci/Proofs.lean` proves all
three through the `Js.Dec.*` step lemmas in `spike/core/ProofciJs.lean`.

Mutants in `tests/fixtures/mistranslate.mjs` cover the planted-defect sweep:
`dec_rmode` (`ROUND_HALF_UP` → `ROUND_DOWN`), `dec_remainder` (no remainder
distribution) and `dec_mul_add` (`times` → `plus`).
