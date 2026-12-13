# Paper 13: exact obstruction code, and the nonempty-deletion gap

Baseline: `eba36a2d71f91c1d87789194d2d67562c5e8165f`, Section 6.

- Lemma 6.1 is verified for the five-letter source, under both empty
  and positive cuts. `source_substitution` gives the same distribution,
  and both different factors have length at least three. The state and
  weight proof adapts the frozen earlier three-letter parser, but the
  actual opening and closing letters in this version are distinct.
- Lemma 6.2 is verified on the exact physical code and nonempty or empty
  pads. The overlap lemma includes both outer gaps. The first guard
  mismatch, not primitivity, synchronizes the two right endpoints.
- Lemma 6.3 is partial. Either visible tag identifies the source symbol,
  but the joint arbitrary-cut transfer, with cuts possibly in the
  padding, still needs assembly.
- The fixed code and both exterior words arise from any failed restricted
  fibre test. Only the unmarked full tree passes the selected test; its
  exact padded length and exponential lower bound are verified.
  This does not yet prove the promised ordinary/rule thickness of its
  grammar or physical substitutability of the whole padded language.
- Lemma 6.4: finite-state filter, substitution, characteristic-sample
  and forcing-inclusion claims are verified. **The printed locking
  statement needs a nonempty deletion target in the manuscript's text
  model.** The Lean counterexample is a positive singleton and the
  learner that always returns it. Its deletion is empty, so the claim
  that the learner identifies the deletion is vacuous. The empty list
  already locks the singleton. The corrected locking statement with
  the nonempty premise is proved. The intended n≥1 lower-bound family
  retains at least one reduced word, so the gap does not affect that
  application. This checkpoint changes no manuscript source.
