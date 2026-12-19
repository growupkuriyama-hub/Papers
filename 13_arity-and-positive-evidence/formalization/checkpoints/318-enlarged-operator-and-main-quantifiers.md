# CP318 — Enlarged printed operator and main-evidence quantifiers

Pinned manuscript: `c5db9b18098cc6caaa32599c1fb77406df989eb5`.
Continues CP317. No TeX or PDF changes.

- **Proposition 7.7 / concrete operator.** `data_exact` already proves
  the finite data really are `K` union the full preimage of `K`
  under normalization when the alphabet inventory is exhaustive.
  `uncapped_language_printed` identifies the resulting native
  hypothesis with the language of the explicit printed tuple
  operator. `printed_enlarged_valid`, `printed_enlarged_characteristic`
  and `printed_uncapped_samples` transfer comparison-promise
  soundness, characteristic samples and their polynomial cost to
  that very operator. No claim is made about polynomial time for
  the unrestricted enumeration.
- **Theorem 2.6.** Four fresh wrappers in
  `Dec19EvidenceQuantifierSmoke.lean` put the fixed numerical
  monomial bound outside the universal quantifier over presentations.
  For characteristic samples and locking the operator/learner
  is shared across presentations. The homogeneous type and
  distribution of the representative are retained in (a), and the
  containing language in (d) ranges over the full comparison
  promise, not just finitely presented targets. These wrappers
  specialize to the positive-presentation and separate nullable-bit
  model used by the existing evidence theorem. The paper's arbitrary
  bivariate polynomial witness is equivalent to some nonnegative
  integer majorant `C(g+T+1)^D`.
- **Empty target.** A new check proves that validity of the underlying
  operator gives the constructed learner an actual empty semantic
  locking sequence for the empty language, not merely vacuous
  identification in the absence of texts. The principal (c) wrapper
  uses the nonempty comparison exactly where required for the
  nonempty-target lock.

The full `lake build P13` passed with warnings as errors after
giving the new local instances distinct names. A preliminary aggregate
build exposed duplicate generated compiler symbols even though the
standalone files passed. Retesting the aggregate import after the
rename is essential for this checkpoint. The enlarged-operator,
ordinary-operator, explicit-quantifier and empty-target named axiom
queries passed with only standard axioms or no axioms. The full smoke
suite and complete audit are not claimed here.

**Next.** Finish the full regression and axiom audit. Review the
bilingual changed proof bodies and add a fixed-edition coverage
record (including the independent-observation proof, the rewritten
crossing-components example, and the exact normalization/presentation
conventions). Release the finish notice only if all current
mathematical entries and both unnumbered definitions are reconciled
against the current TeX. Stop the recurring run only on verified
completion or explicit later stop.
