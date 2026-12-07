# Pinned Test262 conformance probe

This is a small, offline operand-value conformance check for ProofCI's trusted
TypeScript-to-Core lowering (`spike/core/lower.mjs`) and JavaScript Core evaluator
(`spike/core/Core.lean`). It is not a Test262 runner and does not claim suite coverage.

`cases.json` pins Test262 at commit `b0f0d0972a66d8d35665c16edba725889faef15b`.
Thirty-seven supported rows cover binary64 boundaries (NaN, infinities, overflow,
signed zero and subnormal rounding), strict equality, nullish result selection,
logical truthiness/result selection and the explicit `Number(...)` coercions Core
models. Each row is a manually extracted operand-value slice of a named upstream
assertion. The typed operation wrappers receive primitive operands that have already
been evaluated; they do not re-run the whole upstream file or test its reference
resolution, assignments, object wrappers/coercions, or externally visible side effects.

Expected JavaScript values are independent fixed data in `cases.json`. The comparison
uses SameValue semantics: NaN is symbolic and does not mandate one bit payload, while
every non-NaN number is bit-exact, including the sign of zero. Node runs only the
real lowering and is never the semantic oracle.

Six rows are explicitly unsupported. The two mixed-operand addition rows currently
throw Core's TypeError because those operand tags are outside the modelled type pairs.
The hexadecimal, fractional, `Infinity` and `-0` string-to-number rows currently become
stuck because `Js.numOfStr` declines those forms. Every unsupported row also pins its
independent JavaScript expectation, the language behaviour outside the model, the exact
Core outcome and the reason for it. An ordinary correct or wrong value, a different
exceptional class, or a different thrown payload fails the row. A TypeError throw is a
pinned observation for those rows, not a claim that any thrown result is a safe refusal.

Isolated Lean controls keep the comparator honest: addition modelled as subtraction must
differ, NaN must pass SameValue, opposite zero signs must differ, an unsupported row
returning an ordinary wrong value must fail, and stuck/TypeError/other thrown outcomes
must not satisfy one another's declared classifications.

Run inside the ProofCI toolchain image:

```sh
PROOFCI_TOOLCHAIN=1 python3 -m unittest tests.test_test262_conformance -v
```

The run is offline after checkout/image construction, bounded to 43 conformance rows
plus 7 controls, and normally takes seconds. Test262's BSD license and per-file author
attribution are preserved in `LICENSE-test262` and `cases.json`.
