# CP321 — Verification of the 24 December Paper 13 edition

## Scope

- English and Japanese TeX edition `59de7a2084722de2fb46620c76e659b3dbabbcf8`.
- The [crosswalk](../COVERAGE_DEC24.md) matches its 45 numbered entries:
  36 statements, seven definitions, two examples. It also lists what is
  not covered.
- Lean sources checked: commit `2f92b1e0a11f2b8d1915d2318de2e9624384e76b`.

## Checks

All checks ran on GitHub Actions,
[run 51619603080](https://github.com/growupkuriyama-hub/Papers/actions/runs/51619603080),
with Lean 4.19.0 and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

- `lake build P13` passed with warnings as errors.
- All 306 smoke files passed with `-DwarningAsError=true`.
- All 2,597 queries in `Audit.lean` passed. The only axioms that occur
  are `propext`, `Classical.choice` and `Quot.sound`.
- No `sorry`, `sorryAx` or `native_decide` in the sources.
- `tests/check_dec24_roster.py` passed: the entries agree in both
  languages and with the crosswalk, and every Lean name in it is declared.
- The 211 SHA-256 checks of the Paper 11 snapshot passed.

Before the new work, the package of 19 December was rebuilt from `main`
in [run 51610635365](https://github.com/growupkuriyama-hub/Papers/actions/runs/51610635365):
build, 300 smoke files and audit passed.

## New modules

| Module | Content |
| --- | --- |
| `MinimalShortChange` | Lemma 6.7 |
| `MinimalLocalPeriod` | Lemmas 6.9 and 6.10 |
| `TransientWords` | Lemmas 6.1 and 6.3(a), Corollary 6.4, Theorem 2.10 in its present form |
| `WordOperator` | the word operator and the language equality of Section 3.1 |
| `BinaryPresentation` | Lemma 3.7 with its size, Proposition 3.8 |
| `RuntimePolynomial` | the polynomial bound in Proposition 3.3 and for updates |
| `EditionDec24` | least length at a rule, soundness and membership for the word operator, Proposition 3.4 without a cap, Corollaries 7.5 and 7.6 |

One earlier file changed: `short_pair_window_counts` in
`ShortPairLocalPeriod.lean` is no longer private, so that Lemma 6.9 can
use it. The manuscript was not changed.

## To repeat

Run the workflow `verify-13-lean.yml` by hand, or run `sh ./check.sh` in
`formalization/`. Then run `python3 tests/check_dec24_roster.py` and
`sha256sum -c snapshots/paper11.sha256`.
