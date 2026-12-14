# Checkpoint 120: the walk's full caller frame and survey primitives

Proposition 9.2 (formerly 9.1) still needs the complete counting machine. This
checkpoint removes the outstanding frame issue for its repeatedly
called bounded walk and supplies local survey counter instructions.

- `WalkKeeps` composes equality of the entire bit column, for each column
  outside the raw edge scratch area and the walk's mutable registers.
  Deterministic reports store their actual output rows; successful
  nondeterministic selections use the physical selection frame. The
  rows linked through different reports for one tape are provably equal.
- `walk_call_preserves_columns` composes this frame across every
  actual successful transfer, not just the constructed witness choices.
  `returning_walk_preserves_columns` carries it through arbitrarily many
  calls to the exact physical first-return bank at the goal.
  `compiled_returning_walk_framed` gives the actual charged binary trace
  with that same frame.
- `surveyWalkBlock` exposes this walk as a fixed call block in an enclosing
  nondeterministic dispatcher. No internal path can directly halt with
  global acceptance. Every bounded first return is a genuine walk,
  with restored heads and frame; every valid walk has such a return at
  the published debit.
- `arithmetic_bank_report` gives exact physical first exits with the flag
  and output rows for the generic bank arithmetic command. The survey
  increment and positive decrement implement the corresponding integer
  operations with bounded capacity and preserve all other columns.
  Both use the existing real two-track tape routine.

The new `SurveyArithmeticSmoke.lean` verifies ordinary increment and
decrement, overflow and underflow flags, preserved unrelated nonzero
columns, and both aligned heads. The returning-walk regression and
axiom audit remain in the standalone project. No manuscript or
vendored Paper 11 source is edited.

Next: an eight-site descending ordinal scan prepares each selected
walk by copying source, vertex and depth into its three live fields.
The final count comparison must allow exactly the declared number of
successful certificates, not claim completeness of the layer for
untrusted counts. A round-specific edge flag and the layer invariant
are separate. Finish the survey, rounds, and blank-start composition.

Main advanced to `3171d862` independently to fix the two manuscript
edge cases. This checkpoint does not edit the manuscript. It records
that the revised Lemma 6.4 matches the already verified nonempty-deletion
locking theorem. It also adds the exact revised Exchange bound with
coefficient `r+225*choose r 3`, covering the zero-allowance regression.

## Updated proof target
The author requested the latest version. The target is now `0649b246`,
whose PDF refresh does not change the source of `3171d862`. Comparing the
English labelled theorem/lemma/proposition/corollary/example environments
with `eba36a2d` gives 49 old and 50 new labelled statements, with no labels
removed. `lem:minimal` is new as a numbered lemma; both directions are now
proved directly by `minimal_ideal_iff_minimum_image`. `lem:path` moved to 9.1
without a statement change. The remaining changed statements are
notation-only boundary/crossing changes, deletion of the group clause
from the idempotent lemma, and the two remedied Exchange and deletion
edge cases above. The diagnostic statement is unchanged but renumbered
to 9.2; the following two results in §9 are now 9.3 and 9.4. The coverage
table uses the current numbering. No submitted or manuscript sources
were modified during this formalization checkpoint.
