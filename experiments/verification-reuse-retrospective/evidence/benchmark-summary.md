# ProofCI v0.3.2 production cold Action benchmark

Run: https://github.com/nhestrompia/proofci-demo/actions/runs/47629133133

Each row is one fresh `ubuntu-24.04` GitHub-hosted runner. The Action used normal signed full/language image resolution; no image override was supplied. `Action s` is the complete composite Action step duration from the GitHub Actions API, including checkout, provenance verification, image pull, verification, and report upload work inside the Action. `Verifier s` is the report's internal `timings_seconds.total`.

| case | treatment | samples | median Action s | Action samples | median verifier s | verifier samples | median Action reduction |
| --- | --- | ---: | ---: | --- | ---: | --- | ---: |
| rust-clean | before | 4 | 84 | 71, 77, 91, 94 | 22.2 | 21.1, 21.4, 23.0, 25.3 |  |
| rust-clean | after | 4 | 94 | 73, 86, 101, 103 | 29.0 | 20.2, 27.7, 30.4, 36.0 | -11.3% |
| rust-failing | before | 4 | 83 | 80, 82, 84, 120 | 29.6 | 29.2, 29.6, 29.6, 39.6 |  |
| rust-failing | after | 4 | 77 | 74, 75, 79, 101 | 25.1 | 24.4, 24.8, 25.3, 36.3 | 7.2% |
| ts-clean | before | 4 | 98 | 76, 95, 102, 113 | 32.2 | 27.5, 28.9, 35.6, 39.5 |  |
| ts-clean | after | 4 | 77 | 74, 75, 79, 105 | 27.9 | 25.3, 27.1, 28.6, 38.9 | 21.8% |
| ts-failing | before | 4 | 94 | 89, 94, 94, 125 | 44.2 | 40.9, 43.9, 44.6, 70.4 |  |
| ts-failing | after | 4 | 116 | 87, 113, 120, 129 | 48.0 | 40.5, 44.3, 51.7, 65.1 | -23.9% |

## Exact result parity

- `rust-clean-s1`: theorem/status/reason tuples exact match: `true` (4 before, 4 after)
- `rust-clean-s2`: theorem/status/reason tuples exact match: `true` (4 before, 4 after)
- `rust-clean-s3`: theorem/status/reason tuples exact match: `true` (4 before, 4 after)
- `rust-clean-s4`: theorem/status/reason tuples exact match: `true` (4 before, 4 after)
- `rust-failing-s1`: theorem/status/reason tuples exact match: `true` (4 before, 4 after)
- `rust-failing-s2`: theorem/status/reason tuples exact match: `true` (4 before, 4 after)
- `rust-failing-s3`: theorem/status/reason tuples exact match: `true` (4 before, 4 after)
- `rust-failing-s4`: theorem/status/reason tuples exact match: `true` (4 before, 4 after)
- `ts-clean-s1`: theorem/status/reason tuples exact match: `true` (5 before, 5 after)
- `ts-clean-s2`: theorem/status/reason tuples exact match: `true` (5 before, 5 after)
- `ts-clean-s3`: theorem/status/reason tuples exact match: `true` (5 before, 5 after)
- `ts-clean-s4`: theorem/status/reason tuples exact match: `true` (5 before, 5 after)
- `ts-failing-s1`: theorem/status/reason tuples exact match: `true` (5 before, 5 after)
- `ts-failing-s2`: theorem/status/reason tuples exact match: `true` (5 before, 5 after)
- `ts-failing-s3`: theorem/status/reason tuples exact match: `true` (5 before, 5 after)
- `ts-failing-s4`: theorem/status/reason tuples exact match: `true` (5 before, 5 after)

## Provenance and fixture identity

- `rust-clean` sample 1 `after`: `language` image `ghcr.io/nhestrompia/proofci-toolchain@sha256:3e16fd7a01313fa01ba1bfddc61eec53f3e775e274c2ca710585cf12469f1b68`, provenance `verified`, base `16887987c2becb9feac05025b982c7edf8230afb`, head `0cc0f3c295d2ffdd49a63719be73fc7bba0df683`
- `rust-clean` sample 1 `before`: `language` image `ghcr.io/nhestrompia/proofci-toolchain@sha256:624baa93e1396e49b4fd6647cd0a674b3a8ec5f10a59ca9b3ad59e416e48d881`, provenance `verified`, base `16887987c2becb9feac05025b982c7edf8230afb`, head `0cc0f3c295d2ffdd49a63719be73fc7bba0df683`
- `rust-clean` sample 2 `after`: `language` image `ghcr.io/nhestrompia/proofci-toolchain@sha256:3e16fd7a01313fa01ba1bfddc61eec53f3e775e274c2ca710585cf12469f1b68`, provenance `verified`, base `16887987c2becb9feac05025b982c7edf8230afb`, head `0cc0f3c295d2ffdd49a63719be73fc7bba0df683`
- `rust-clean` sample 2 `before`: `language` image `ghcr.io/nhestrompia/proofci-toolchain@sha256:624baa93e1396e49b4fd6647cd0a674b3a8ec5f10a59ca9b3ad59e416e48d881`, provenance `verified`, base `16887987c2becb9feac05025b982c7edf8230afb`, head `0cc0f3c295d2ffdd49a63719be73fc7bba0df683`
- `rust-clean` sample 3 `after`: `language` image `ghcr.io/nhestrompia/proofci-toolchain@sha256:3e16fd7a01313fa01ba1bfddc61eec53f3e775e274c2ca710585cf12469f1b68`, provenance `verified`, base `16887987c2becb9feac05025b982c7edf8230afb`, head `0cc0f3c295d2ffdd49a63719be73fc7bba0df683`
- `rust-clean` sample 3 `before`: `language` image `ghcr.io/nhestrompia/proofci-toolchain@sha256:624baa93e1396e49b4fd6647cd0a674b3a8ec5f10a59ca9b3ad59e416e48d881`, provenance `verified`, base `16887987c2becb9feac05025b982c7edf8230afb`, head `0cc0f3c295d2ffdd49a63719be73fc7bba0df683`
- `rust-clean` sample 4 `after`: `language` image `ghcr.io/nhestrompia/proofci-toolchain@sha256:3e16fd7a01313fa01ba1bfddc61eec53f3e775e274c2ca710585cf12469f1b68`, provenance `verified`, base `16887987c2becb9feac05025b982c7edf8230afb`, head `0cc0f3c295d2ffdd49a63719be73fc7bba0df683`
- `rust-clean` sample 4 `before`: `language` image `ghcr.io/nhestrompia/proofci-toolchain@sha256:624baa93e1396e49b4fd6647cd0a674b3a8ec5f10a59ca9b3ad59e416e48d881`, provenance `verified`, base `16887987c2becb9feac05025b982c7edf8230afb`, head `0cc0f3c295d2ffdd49a63719be73fc7bba0df683`
- `rust-failing` sample 1 `after`: `language` image `ghcr.io/nhestrompia/proofci-toolchain@sha256:3e16fd7a01313fa01ba1bfddc61eec53f3e775e274c2ca710585cf12469f1b68`, provenance `verified`, base `16887987c2becb9feac05025b982c7edf8230afb`, head `0cc0f3c295d2ffdd49a63719be73fc7bba0df683`
- `rust-failing` sample 1 `before`: `language` image `ghcr.io/nhestrompia/proofci-toolchain@sha256:624baa93e1396e49b4fd6647cd0a674b3a8ec5f10a59ca9b3ad59e416e48d881`, provenance `verified`, base `16887987c2becb9feac05025b982c7edf8230afb`, head `0cc0f3c295d2ffdd49a63719be73fc7bba0df683`
- `rust-failing` sample 2 `after`: `language` image `ghcr.io/nhestrompia/proofci-toolchain@sha256:3e16fd7a01313fa01ba1bfddc61eec53f3e775e274c2ca710585cf12469f1b68`, provenance `verified`, base `16887987c2becb9feac05025b982c7edf8230afb`, head `0cc0f3c295d2ffdd49a63719be73fc7bba0df683`
- `rust-failing` sample 2 `before`: `language` image `ghcr.io/nhestrompia/proofci-toolchain@sha256:624baa93e1396e49b4fd6647cd0a674b3a8ec5f10a59ca9b3ad59e416e48d881`, provenance `verified`, base `16887987c2becb9feac05025b982c7edf8230afb`, head `0cc0f3c295d2ffdd49a63719be73fc7bba0df683`
- `rust-failing` sample 3 `after`: `language` image `ghcr.io/nhestrompia/proofci-toolchain@sha256:3e16fd7a01313fa01ba1bfddc61eec53f3e775e274c2ca710585cf12469f1b68`, provenance `verified`, base `16887987c2becb9feac05025b982c7edf8230afb`, head `0cc0f3c295d2ffdd49a63719be73fc7bba0df683`
- `rust-failing` sample 3 `before`: `language` image `ghcr.io/nhestrompia/proofci-toolchain@sha256:624baa93e1396e49b4fd6647cd0a674b3a8ec5f10a59ca9b3ad59e416e48d881`, provenance `verified`, base `16887987c2becb9feac05025b982c7edf8230afb`, head `0cc0f3c295d2ffdd49a63719be73fc7bba0df683`
- `rust-failing` sample 4 `after`: `language` image `ghcr.io/nhestrompia/proofci-toolchain@sha256:3e16fd7a01313fa01ba1bfddc61eec53f3e775e274c2ca710585cf12469f1b68`, provenance `verified`, base `16887987c2becb9feac05025b982c7edf8230afb`, head `0cc0f3c295d2ffdd49a63719be73fc7bba0df683`
- `rust-failing` sample 4 `before`: `language` image `ghcr.io/nhestrompia/proofci-toolchain@sha256:624baa93e1396e49b4fd6647cd0a674b3a8ec5f10a59ca9b3ad59e416e48d881`, provenance `verified`, base `16887987c2becb9feac05025b982c7edf8230afb`, head `0cc0f3c295d2ffdd49a63719be73fc7bba0df683`
- `ts-clean` sample 1 `after`: `language` image `ghcr.io/nhestrompia/proofci-toolchain@sha256:bdbffb1ec8086ae6e8c776b3cd6c21ef90bda492248b88dee79497b3101ace6d`, provenance `verified`, base `16887987c2becb9feac05025b982c7edf8230afb`, head `0cc0f3c295d2ffdd49a63719be73fc7bba0df683`
- `ts-clean` sample 1 `before`: `language` image `ghcr.io/nhestrompia/proofci-toolchain@sha256:53211594aed3d94793010beddf3864e5bfc56b5b6038280534d4d8eedabb2515`, provenance `verified`, base `16887987c2becb9feac05025b982c7edf8230afb`, head `0cc0f3c295d2ffdd49a63719be73fc7bba0df683`
- `ts-clean` sample 2 `after`: `language` image `ghcr.io/nhestrompia/proofci-toolchain@sha256:bdbffb1ec8086ae6e8c776b3cd6c21ef90bda492248b88dee79497b3101ace6d`, provenance `verified`, base `16887987c2becb9feac05025b982c7edf8230afb`, head `0cc0f3c295d2ffdd49a63719be73fc7bba0df683`
- `ts-clean` sample 2 `before`: `language` image `ghcr.io/nhestrompia/proofci-toolchain@sha256:53211594aed3d94793010beddf3864e5bfc56b5b6038280534d4d8eedabb2515`, provenance `verified`, base `16887987c2becb9feac05025b982c7edf8230afb`, head `0cc0f3c295d2ffdd49a63719be73fc7bba0df683`
- `ts-clean` sample 3 `after`: `language` image `ghcr.io/nhestrompia/proofci-toolchain@sha256:bdbffb1ec8086ae6e8c776b3cd6c21ef90bda492248b88dee79497b3101ace6d`, provenance `verified`, base `16887987c2becb9feac05025b982c7edf8230afb`, head `0cc0f3c295d2ffdd49a63719be73fc7bba0df683`
- `ts-clean` sample 3 `before`: `language` image `ghcr.io/nhestrompia/proofci-toolchain@sha256:53211594aed3d94793010beddf3864e5bfc56b5b6038280534d4d8eedabb2515`, provenance `verified`, base `16887987c2becb9feac05025b982c7edf8230afb`, head `0cc0f3c295d2ffdd49a63719be73fc7bba0df683`
- `ts-clean` sample 4 `after`: `language` image `ghcr.io/nhestrompia/proofci-toolchain@sha256:bdbffb1ec8086ae6e8c776b3cd6c21ef90bda492248b88dee79497b3101ace6d`, provenance `verified`, base `16887987c2becb9feac05025b982c7edf8230afb`, head `0cc0f3c295d2ffdd49a63719be73fc7bba0df683`
- `ts-clean` sample 4 `before`: `language` image `ghcr.io/nhestrompia/proofci-toolchain@sha256:53211594aed3d94793010beddf3864e5bfc56b5b6038280534d4d8eedabb2515`, provenance `verified`, base `16887987c2becb9feac05025b982c7edf8230afb`, head `0cc0f3c295d2ffdd49a63719be73fc7bba0df683`
- `ts-failing` sample 1 `after`: `language` image `ghcr.io/nhestrompia/proofci-toolchain@sha256:bdbffb1ec8086ae6e8c776b3cd6c21ef90bda492248b88dee79497b3101ace6d`, provenance `verified`, base `16887987c2becb9feac05025b982c7edf8230afb`, head `0cc0f3c295d2ffdd49a63719be73fc7bba0df683`
- `ts-failing` sample 1 `before`: `language` image `ghcr.io/nhestrompia/proofci-toolchain@sha256:53211594aed3d94793010beddf3864e5bfc56b5b6038280534d4d8eedabb2515`, provenance `verified`, base `16887987c2becb9feac05025b982c7edf8230afb`, head `0cc0f3c295d2ffdd49a63719be73fc7bba0df683`
- `ts-failing` sample 2 `after`: `language` image `ghcr.io/nhestrompia/proofci-toolchain@sha256:bdbffb1ec8086ae6e8c776b3cd6c21ef90bda492248b88dee79497b3101ace6d`, provenance `verified`, base `16887987c2becb9feac05025b982c7edf8230afb`, head `0cc0f3c295d2ffdd49a63719be73fc7bba0df683`
- `ts-failing` sample 2 `before`: `language` image `ghcr.io/nhestrompia/proofci-toolchain@sha256:53211594aed3d94793010beddf3864e5bfc56b5b6038280534d4d8eedabb2515`, provenance `verified`, base `16887987c2becb9feac05025b982c7edf8230afb`, head `0cc0f3c295d2ffdd49a63719be73fc7bba0df683`
- `ts-failing` sample 3 `after`: `language` image `ghcr.io/nhestrompia/proofci-toolchain@sha256:bdbffb1ec8086ae6e8c776b3cd6c21ef90bda492248b88dee79497b3101ace6d`, provenance `verified`, base `16887987c2becb9feac05025b982c7edf8230afb`, head `0cc0f3c295d2ffdd49a63719be73fc7bba0df683`
- `ts-failing` sample 3 `before`: `language` image `ghcr.io/nhestrompia/proofci-toolchain@sha256:53211594aed3d94793010beddf3864e5bfc56b5b6038280534d4d8eedabb2515`, provenance `verified`, base `16887987c2becb9feac05025b982c7edf8230afb`, head `0cc0f3c295d2ffdd49a63719be73fc7bba0df683`
- `ts-failing` sample 4 `after`: `language` image `ghcr.io/nhestrompia/proofci-toolchain@sha256:bdbffb1ec8086ae6e8c776b3cd6c21ef90bda492248b88dee79497b3101ace6d`, provenance `verified`, base `16887987c2becb9feac05025b982c7edf8230afb`, head `0cc0f3c295d2ffdd49a63719be73fc7bba0df683`
- `ts-failing` sample 4 `before`: `language` image `ghcr.io/nhestrompia/proofci-toolchain@sha256:53211594aed3d94793010beddf3864e5bfc56b5b6038280534d4d8eedabb2515`, provenance `verified`, base `16887987c2becb9feac05025b982c7edf8230afb`, head `0cc0f3c295d2ffdd49a63719be73fc7bba0df683`

## Balanced order evidence

The matrix plans treatment order as before/after, after/before, before/after, after/before across samples 1–4 for every case. Every measurement uses a separate fresh runner, so no second treatment can reuse the first treatment's image or workspace. Actual observed start order:

- `rust-clean` sample 1: before then after
- `rust-clean` sample 2: after then before
- `rust-clean` sample 3: before then after
- `rust-clean` sample 4: before then after
- `rust-failing` sample 1: before then after
- `rust-failing` sample 2: before then after
- `rust-failing` sample 3: before then after
- `rust-failing` sample 4: before then after
- `ts-clean` sample 1: before then after
- `ts-clean` sample 2: after then before
- `ts-clean` sample 3: before then after
- `ts-clean` sample 4: before then after
- `ts-failing` sample 1: after then before
- `ts-failing` sample 2: after then before
- `ts-failing` sample 3: after then before
- `ts-failing` sample 4: after then before
