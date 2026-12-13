# Checkpoint 14: close Theorem 3.5

Target: the provisional final manuscript at `eba36a2d`.
The combined checked statement is
`P13.Collect.uniform_reduction_metered` in `P13/UniformReduction.lean`.

- **One fixed bounded regular language.** The frame-language expression
  from checkpoint 13 lies inside a single fixed ordered product of stars,
  proved via `Fits`. The same product works for every word, not just
  each output separately. Its length-bounded cardinality has degree
  (k=|A|^c), where (c=3+|A||S|^2).
- **Quotient growth.** The images of its length-bounded words under
  universal typed distribution classes cover all classes reachable
  by words of that length. Neither injectivity nor a unique normal
  form is assumed.
- **Executable reduction and cost.** A metered version projects to the
  actual collecting scan. Output powers are expanded by explicitly
  putting one copy of the short base before the accumulated output,
  proved equal to the original expansion. Debit the suffix length
  traversal, taking and dropping the first (c) cells, each key probe
  on words of length (c), entry-list copying, and constant cut work.
  These are list-cell upper charges with a fixed alphabet/semigroup
  and unit-cost index/counter operations; instrumentation overhead and
  Lean compiler runtime are not modeled. A cut routine on the finitely
  many short keys has a finite allowance. Output is charged for the
  emitted copies, separators, and list appends.
- **Bound.** On input length (n), the metered mathematical algorithm
  has debit at most
  (n(n+C)+7n+12k+2), with
  (C=1+4c+6+(8c+16)(k+1)+k+	ext{cutAllowance}).
  The proof uses the actual suffix decrease, distinct keys, preserved
  output length, and the nonempty repeated loop. It does not assume
  that few codomain words imply fast execution.

Next: establish Lemma 4.1 with positive slots and independent
observer types (the arbitrary tuple promise is already available).
Then formalize the linear nondeleting MCFG rule evaluator, accepting
NFA annotation and path contraction (Lemma 4.2); only then use those
facts in the saved-length and record-count argument of §4. The
one-hole descent and diagonal degree-eight proof remain separate.

Standalone result: eleven smoke files and 85 audited declarations;
no `sorryAx` or warning.
