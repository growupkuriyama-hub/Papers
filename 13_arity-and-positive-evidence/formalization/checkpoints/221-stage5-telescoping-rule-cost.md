# Checkpoint 221: Stage-5 marked-rule distance formula

New target: both English and Japanese sources of PR #707 (`b0f324b9`).
No manuscript/PDF edits in this formalization. Earlier results are
reported against their verified hypotheses, not treated as a check
of a newly printed proof by default.

## Checked in this checkpoint

* In Lemma 2.4(b), `ShortPlan.ruleWeight` is (m(pi)) and
  `ShortPlan.debit` is its nonnegative excess (delta(pi)).
  `tree_weight_telescope` gives the exact cancellation of the
  nonroot minima, counting each child occurrence.
* `marked_path_cost_le` extracts the dependency path of an actual
  marked use. `marked_path_realize` fills all siblings by shortest
  original trees and attains the exact path charge.
  `marked_minimum_iff_path` is the two-sided threshold statement.
  `DependencyPath.short_simplify` removes repeated labels without
  increasing cost, even if the deleted cycle costs zero.
* `marked_bit_iff_weighted_path` compares that formula to the old
  marked-bit implementation for every individual rule and
  every threshold. It does not use the old algorithm as an axiom.

The definition of trim and the interval and common-context parts
remain covered by checkpoint 217. The positive-data guard in
Lemma 7.9 matches the existing `Characteristic` and `identifies`
interfaces: equality after the sample applies only inside the
target language; forcing inclusion for comparison languages is
a separate statement via `forces_inclusion`. The updated query
size qualification in Proposition 7.4 matches the existing
metered query chart. Proposition 2.8(b)'s bounded-codomain
conclusion is asserted only on the positive side, as in the
existing equivalence and uniform reduction.

The new positive polarity in the proof of Proposition 9.2 already
matches the total binary DFA-emptiness reduction of checkpoint
216. Its standard cited source hardness and closure facts remain
external. Checkpoint 220 verifies the prepared explicit-graph
reader, but it does not compute DFA nonemptiness hardness.

## Next checks

Verify the new Section 8.1 implementation: one unmarked height
chart on (|V|) labels, one weighted dependency chart, every
marked cost read from the same distance vector, then connect it
to the one-sided decision and its operation/bit budget. The old
bit-per-rule bound is still valid for the old implementation only.
The new nested-window proof in 5.6 and Stage-5 normalizations in
the appendices require proof-route alignment separately.
