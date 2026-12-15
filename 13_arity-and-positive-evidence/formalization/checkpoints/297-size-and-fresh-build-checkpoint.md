# 297 — Counted label/rule bounds and fresh build evidence

The compiled grammar has at most |G| labels and at most |G| distinct
rules separately, from the edit-debit theorem and the exact finite tag
and label cardinalities. This bounds the table counts, not yet the
full presentation measure that also charges rank and written symbols.
The new bound passed Lean 4.19 warning-as-error and its named axiom
audit (no sorryAx).

Fresh verification this run:

- At 453ad777a484 (PR #793): clean formalization package build completed.
  All 270 smoke files passed with warnings disallowed. Two tests initially
  lacked separately imported Mathlib cache targets; the missing cache
  targets were provisioned and those two tests then passed. These are
  environmental missing-olean errors, not Lean proof failures.
- At the same baseline: the full existing Audit.lean, all 2,571 named
  axiom checks, completed with exit code zero. No sorryAx, errors
  or warnings in that audit. New results also have named checks in
  their individual smoke files.
- At 6aab79382cdf (PR #798): incremental whole package build and
  all five new module smoke/axiom files passed. At later checkpoints
  individual newly added checks passed; the 270-test clean result
  is not relabelled as a later fresh run.

Still required: reverse derivation decode for the actual compiled
grammar, full weighted size and multiplicity/thickness proof, and
the final fixed-cap sample and work theorem. Old theorem
coverage and the new bilingual roster are not a substitute for
statement-by-statement reconciliation.
