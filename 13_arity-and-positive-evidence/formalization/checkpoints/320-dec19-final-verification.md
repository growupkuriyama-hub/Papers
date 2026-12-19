# CP320 — Final verification of the 19 December Paper 13 edition

## Scope

- English and Japanese active TeX edition:
  `c5db9b18098cc6caaa32599c1fb77406df989eb5` (#854). Compared both trees
  against Papers/main immediately before the final checkpoint.
- The [current claim-to-witness map](../COVERAGE_DEC19.md) lists all
  34 numbered mathematical claims, 3 numbered definitions, 3 numbered
  examples, and the 2 unnumbered definitions. Scope is the stated
  mathematical results and definitions, not a line-by-line encoding
  of all prose or the particular proof presentation in TeX.
- Lean sources checked: `283969f8ba776c0f8b1f2d9d0f206c323ee5f47d`
  (#857). The aggregate source is unchanged since the passing CP318
  build; CP319 updated the crosswalk and strengthened the locking
  regression, which was rerun separately with the pinned toolchain.
- The old Stage 9 snapshot is retained separately.

## Checks

- Lean 4.19.0 (release revision `6caaee842e94`), mathlib
  `c44e0c8ee63ca166450922a373c7409c5d26b00b`:
  `lake build P13` passed with warnings as errors.
- All 300 smoke files passed with `-DwarningAsError=true`.
- All 2,571 named queries in `Audit.lean` passed; no warnings,
  errors or `sorryAx`. The seven current-edition smoke files also
  contain 32 focused axiom queries, including the all-target
  locking statement. These counts are checks, not counts of distinct
  mathematical claims.
- The bilingual pinned statement roster and ordered crosswalk
  matched. All 211 migrated dependency-file SHA-256 checks passed.

The edition-specific work verifies the new operator's strict links,
decompositions, start rules, nullable bit and rank ceiling against the
actual native hypothesis, carries equality through unrestricted
enlargement, and reconciles the four main quantifier orders including
the empty-language lock. It also rechecks the two-hole record bound,
the latest explicit type formulation, and the relocated rectangle
equivalence. Neither manuscript nor PDF was modified for verification.

To reproduce from `formalization/`: `sh ./check.sh` (or run the smoke
files individually with warnings as errors), then
`python3 -IWerror tests/check_dec19_roster.py` and
`sha256sum -c snapshots/paper11.sha256`. The roster comparison needs
the historical source pins available in the Git object store.
