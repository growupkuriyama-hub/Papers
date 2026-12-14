# Checkpoint 81: effective Parikh construction

Target: provisional-final Paper 13, `eba36a2d71f91c1d87789194d2d67562c5e8165f`.

- `small_cut` removes a neutral single-hole frame of height at most
  the number of labels plus one: its children are simple. The cut
  strictly reduces nodes, changes the additive mass by precisely the
  frame's mass, and leaves the frame's root label available. These
  statements include nullable, unit, and branching productions.
- Every derivation decomposes into a bounded seed and a legal history.
  Removing repeats after their first appearance preserves the final
  labels. All subsequent multiplicities can be arbitrary. The reverse
  construction uses actual parse-frame insertion, not a balance-only
  argument. The explicit bounded tree and frame lists have exact
  membership. No finite-list ordering is extracted from a quotient.
- `cfg_codes_exact` composes the construction with effective native
  binary normalization, using concrete finite rosters of its labels and
  letters. `LinearCode.coeff_exact` checks the exact conventional
  linear-set formula with one natural coefficient per period position.
  Coefficients may be zero and repeated period values are allowed.
- `exponent_codes_exact` specializes this to the CFGs of checkpoint
  80. The executable regression covers (S \to a\mid SS), including
  the pump that adds one (a), and excludes an empty yield.
- Still open: compute all relevant rosters inside the final Boolean
  driver, separate the empty-word bit, and decide simultaneous
  membership/exclusion of the finite unions of linear sets. See
  checkpoint 80 for the proposed binary-carry construction. Start by
  proving the one-coordinate carry/value invariant with initial base,
  nonnegative carry, and a padded all-zero result suffix.
