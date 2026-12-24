# CP322 — Verification of the 25 December Paper 13 edition

## Scope

- English and Japanese TeX edition `e860439174060942b21589818d57b02528202758`,
  in which Sections 6.2 to 6.5 were shortened.
- The [crosswalk](../COVERAGE_DEC25.md) matches its 43 numbered entries:
  34 statements, seven definitions, two examples. It also lists what is
  not covered.
- Lean sources checked: commit `origin/13/lean-sec6
dfbb9917df14a05b2e7a3d8c506fa2ab07831e89`.

## Checks

All checks ran on GitHub Actions,
[run 51636920453](https://github.com/growupkuriyama-hub/Papers/actions/runs/51636920453),
with Lean 4.19.0 and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

- `lake build P13` passed with warnings as errors.
- All 309 smoke files passed with `-DwarningAsError=true`.
- All 2608 queries in `Audit.lean` passed. The only axioms that occur
  are `propext`, `Classical.choice` and `Quot.sound`.
- No `sorry`, `sorryAx` or `native_decide` in the sources.
- `tests/check_dec25_roster.py` and the SHA-256 checks of the Paper 11
  snapshot passed.

## New modules

| Module | Content |
| --- | --- |
| `FewPlaces` | display (3) from minimality, the two passes, Lemma 6.7 |
| `ShortPowers` | Lemma 6.6, and a long whole subtree in a long interval |
| `PowerBound` | Lemma 6.8 |
| `SlotLength` | Lemma 6.9 and the length of one slot |

No earlier Lean file changed, apart from the import list and `Audit.lean`.
The manuscript was not changed during this check.
