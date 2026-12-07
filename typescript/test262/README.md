# Pinned Test262 conformance probe

This is a small, offline conformance check for ProofCI's trusted TypeScript-to-Core
lowering (`spike/core/lower.mjs`) and JavaScript Core evaluator (`spike/core/Core.lean`).
It is not a Test262 runner and does not claim suite coverage.

`cases.json` pins Test262 at commit `b0f0d0972a66d8d35665c16edba725889faef15b`.
Thirty-seven supported assertion-level rows cover binary64 boundaries (NaN, infinities,
overflow, signed zero and subnormal rounding), strict equality, nullish coalescing,
logical truthiness and the explicit `Number(...)` coercions Core models. Six rows are
explicitly unsupported: implicit arithmetic/string coercion and hexadecimal, fractional,
infinite and `-0` string-to-number inputs. Those rows must leave the model uncomputed;
a wrong answer, or a later correct answer without moving the row to supported, fails.

Extraction was manual and assertion-level. The primitive operands are passed through
small typed operation wrappers, so every row invokes the real lowering and evaluator.
Expected values are independent fixed data in `cases.json`; numbers are exact binary64
bit patterns. Node is never executed as the oracle during the conformance run. A separate
negative control models addition as subtraction and must be reported as a difference,
so a comparator that always passes cannot produce a green run.

Run inside the ProofCI toolchain image:

```sh
PROOFCI_TOOLCHAIN=1 python3 -m unittest tests.test_test262_conformance -v
```

The run is offline after checkout/image construction, bounded to 43 conformance rows
plus one control, and normally takes seconds. Test262's BSD license and per-file author
attribution are preserved in `LICENSE-test262` and `cases.json`.
