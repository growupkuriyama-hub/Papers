# Same alternatives at independently replaceable sites

This checkpoint isolates the two structural reasons a common
alternative is valid in the revised Appendix C.

- `CFGIndependentMarks.lean` packs any ordered nonempty list of
  disjoint, actually witnessed subderivations into one parse plan.
  It retains each before/after derivation and the exact original
  positions, not just a reordering of the witnesses.
- `CFGTwoMaskReplay.lean` uses independent masks on selected
  occurrences and on intervening gap subtrees. The result is
  always a genuine derivation. `BatchSite.same_alternative`
  specializes this to a list of original sites with the same
  nonterminal and explicitly installs one common new derivation
  at whichever of those sites are chosen.
- `LocalPeriodSamePhase.lean` proves that equal types at the same
  label in one typed-shortest source mean equal widths. An exact
  periodic-coordinate lemma then gives equality of the two literal
  fringe fragments for equal phases and widths; outward rounding
  stays in an aligned lot. No claim is made that either fringe
  fragment has its own grammar derivation.
- `LocalPeriodCellType.lean` handles the cell-type selection:
  precisely (r) proposed types are used, all equal, out of the
  (rcdot|operatorname{corner}|) cells. The output product in its
  corner has the prescribed idempotent power. In an actual
  typed-shortest derivation, any genuinely shortened interval
  with such an absorbing idempotent must be in the minimal ideal,
  by (F). The original and shorter words may differ in length
  modulo the period of the original word.

Smoke checks select an intervening gap independently of its two
neighboring replacements, and check a matching and a mismatching
phase in an actual periodic word.

Still needed: group the long-lot witnesses by the finite joint key,
keep the matched fixed fringe pieces protected on the joint plan,
construct the in-window cell shortenings and transport the common
replacement, then form the short codes and connect their witnessed
acceptance to the compact-record count. This does not establish
the full local period bound or the paper's new degree.
