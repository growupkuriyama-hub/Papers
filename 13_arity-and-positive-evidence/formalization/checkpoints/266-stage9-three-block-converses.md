# Checkpoint 266: Stage 9 Three blocks converses

The new Chapter 2 result `th:pair` in both classification sources
(`88ce714`, PDFs `75ac695e`) now has kernel-checked proofs of
the four implications in the paper's proof diagram, at the
word-list and transition-function level. Earlier directions are
in checkpoint 264; the new module is `P13/ThreeBlockSemigroup.lean`.

- `three_blocks_to_exposed` implements the finite collision,
  using the strictly greater number of binary block sequences.
  Equal positive block lengths and pairwise distinct spelling give
  injective parsing of arbitrary block lists. The two clean words
  survive a common positive idempotent power as distinct equal-length
  words, so they cannot commute. The power of the reset sandwich has
  a strictly lower idempotent value, as witnessed by the original
  accepting and rejecting pads. This uses two not necessarily equal
  positive idempotent exponents; the evidence carries no exponent bound.
- `three_blocks_to_dfa` runs the previous construction for each
  complete finite DFA. It uses the opposite of the endomorphism
  monoid so products are applied in reading order. Applying the product
  equalities at the reachable padded state gives both loops, the
  positive reset and the same separating suffix.

Lean 4.19 with pinned mathlib checked the module, its imported
round-trip smoke test and three named axiom checks. The audit allows
only `propext`, `Classical.choice` and `Quot.sound`; no `sorryAx`.
The printed proof diagram is covered. A direct API bridge from the
general word-list result to the existing `P13.Observation` predicates
and the executable corollary are still to be checked. No new full
manuscript completion claim is made.

Next: the Observation bridge, per-test independence, and the
reachable-state/ordered pair component criterion with its actual
quadratic running-time budget. Separately continue the full baseline
build and check the cap/Boolean-emptiness changes (checkpoint 265).
