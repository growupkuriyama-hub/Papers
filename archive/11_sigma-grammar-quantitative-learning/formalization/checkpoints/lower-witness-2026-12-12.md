# Paper 11: complete fixed-alphabet lower-bound certificate

Working base: b6eaee7db7cf8532d25b584537efdbf06ae7a7ac (PR #352).
The lower-bound manuscript proof is unchanged.

- The original finite RHS presentations are implemented directly.
  The full and reduced targets use the same rule table and distinct
  starts. The two start languages are proved equal to the full
  encoded source language and the language requiring a reduced token.
- The grammar rule-plus-RHS size is bounded by
  (1+5n)(2kappa+3), and every productive original nonterminal has
  a yield of length at most (2n+1)kappa. The code width kappa is
  fixed before choosing n. The second bound is ordinary thickness,
  not thickness of the typed refinement.
- The output type k selects exactly L minus the unique all-full
  word. This word has length kappa(3*2^n-2), at least 2^n.
  Both target languages are finite and (at n≥1) nonempty and
  substitutable under the original typing, with no new letter.
- Arbitrary eligible characteristic-sample operators and TxtEx
  learners are covered: a characteristic sample must contain the
  long word if the operator has a characteristic sample for the
  reduced target, and a semantic lock must contain it if the
  learner identifies the reduced target. Thus this is not a
  lower bound for one particular algorithm.
- The code certificate is obtained from any transient idempotent
  with a noncommutative fibre under the original onto typing; the
  non-group corner formulation and failure of (F) are also supplied.

Theorem 4.2 is checked. Theorem B is still partial: failure of (F)
forces exponential evidence, and the long word is its only same-type
representative. Transfer of the latter obstruction to binary
presentations and the sharper positive degree still need certification.
The executable word learner and its runtime remain separate.
Only Lean files and checkpoints changed.
