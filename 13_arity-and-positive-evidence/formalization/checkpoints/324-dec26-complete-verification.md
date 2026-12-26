# CP324 — The December 26 edition

## Scope

- English and Japanese TeX edition `ef899627fa39f579b34bb6535c4ea23974a682d3`.
- The [crosswalk](../COVERAGE_DEC26.md) matches its 40 numbered entries:
  31 statements, seven definitions, two examples. It also lists passages
  outside the numbered entries that are checked now.
- Lean sources checked: commit `fabb386475b2d5dfcd5ad5240ec31c9443e8fb53`.

## Checks

All checks ran on GitHub Actions, [run 51917222297](https://github.com/growupkuriyama-hub/Papers/actions/runs/51917222297),
with Lean 4.19.0 and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

- `lake build P13` passed with warnings as errors.
- All 316 smoke files passed with `-DwarningAsError=true`.
- All 2671 queries in `Audit.lean` passed. The only axioms that occur
  are `propext`, `Classical.choice` and `Quot.sound`.
- No `sorry`, `sorryAx` or `native_decide` in the sources.
- `tests/check_dec26_roster.py` passed.

## New modules

| Module | Content |
| --- | --- |
| `EditionDec26` | Theorem 2.6 with the printed condition, Lemma 3.2 |
| `FixedOperator26` | one explicit operator and its learner for Theorem 2.6(b) and (c) |
| `TCDecision26` | the reformulation of the commutation condition by primitive words, and a test in polynomially many steps |
| `NestedExample` | the nested language of Example 5.5 |
| `BracketExample` | the languages W_n under two typings |
| `OrderExample`, `OrderCharacteristic` | the example on the order of the data in Section 3.5 |
| `PathPattern` | the length of a completion at the end of Section 6, the update times of Corollary 3.12 |
| `TextObstruction`, `ThreeBlocks` | the class with fan-out above the number of holes is not learnable |

`CrossingExample` was generalized so that both languages of Example 5.5
use the same argument. Astra 6.3 wrote these modules. Claude repaired the
last open goal, in `ThreeBlocks`, registered the modules, extended the
workflow to the December 26 files and wrote the crosswalk. The match
between the Lean statements and the printed ones was made by these AI
systems and has not been reviewed independently.
