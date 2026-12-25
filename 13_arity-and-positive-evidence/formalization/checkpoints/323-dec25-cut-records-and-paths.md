# CP323 — Cut records, four-edge paths and the exponent bound

## Scope

- English and Japanese TeX edition `7dc4ad08903ef87d6983a3965415c71e27906896`,
  whose Lemmas 6.5 to 6.7 have new statements or new proofs.
- The [crosswalk](../COVERAGE_DEC25.md) matches its 40 numbered entries:
  31 statements, seven definitions, two examples. The statements outside
  Lemmas 6.5 and 6.6 agree with those compared before.
- Lean sources checked: commit `02a7000bcc54bea2a531895c322b6a67dcbee49f`.

## Checks

All checks ran on GitHub Actions,
[run 51785438417](https://github.com/growupkuriyama-hub/Papers/actions/runs/51785438417),
with Lean 4.19.0 and mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`.

- `lake build P13` passed with warnings as errors.
- All 314 smoke files passed with `-DwarningAsError=true`.
- All 2623 queries in `Audit.lean` passed. The only axioms that occur
  are `propext`, `Classical.choice` and `Quot.sound`.
- No `sorry`, `sorryAx` or `native_decide` in the sources.
- `tests/check_dec25_roster.py` passed.

## New modules

| Module | Content |
| --- | --- |
| `CutRecords` | Lemma 6.5, both parts, with the printed number of records |
| `PathCount` | the number of four-edge paths, the lowest node covering one label, the exchange of one label |
| `PathBound` | Lemma 6.6 |
| `PathPower` | Lemma 6.7 |
| `PathSlot` | the length of one slot with the new exponent bound |

No earlier Lean file changed, apart from the import list and `Audit.lean`.
The manuscript was not changed during this check. The match between the
Lean statements and the printed ones was made by an AI (Claude) and has
not been reviewed independently.
