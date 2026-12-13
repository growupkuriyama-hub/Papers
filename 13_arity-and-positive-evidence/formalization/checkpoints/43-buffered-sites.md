# 43. Quantitative selection of padded sites

Part of Lemma 5.5, continuing checkpoint 42. Only Lean, test,
coverage and checkpoint files for Paper 13 were changed.

- `wide_forks_in_interval` lifts all enumerated branches of the
  actual tiles into the original parse, proves their exact count,
  and retains their between-tile order and within-tile nesting.
- `buffered_site_group` groups by the nonterminal and both
  boundary phases. The largest of the finite key classes has
  enough occurrences. In a single class the checked distinct-
  powers argument forces equal widths. Retaining alternate rows
  loses at most a factor of two and gives one entire omitted
  subtree as a gap buffer.
- `select_padded_sites` reserves the two end copies, rounds each
  selected interval outwards and adds one whole copy on either
  side. The resulting sites have the same width, are aligned and
  disjoint, and have common label and rounding. The count is
  proved as the exact product inequality
  U-4 < (2*N*b^2*n + 2*h + 1)*(B+2), which gives the displayed
  lower bound without an integer approximation.
- `paddedReplacement_eq` uses exact periodic fragments and the
  proved equality of widths, not a typed-shortest parse. Given
  common-label framed sites, `replay_padded_group` uses their
  real contexts to install one derivation at an arbitrary
  subcollection, with original material in all gaps.

Still needed to mark Lemma 5.5 complete: turn the selected
wide-node rows into the common-label frames and connect the
padded-word spelling at those intervals to the simultaneous
replay. This is not yet the image-size descent. Continue with
the exact extra-copy guards and split/replay interfaces.
