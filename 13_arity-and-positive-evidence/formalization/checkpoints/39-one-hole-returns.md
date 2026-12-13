# 39. Constant-image returns and distinct powers

Target: Section 5 of the pinned Paper 13 manuscript.

- Lemma 5.2: `ImageReturn.anchor` represents the positive anchored
  product. Every prefix image lies inside the original image in the
  faithful right regular action. The assumption of equal cardinality
  makes this inclusion equality. A repeated prefix fixes its image
  pointwise on multiplying by the return factor. Finite fibre counting
  gives three equal prefixes from exactly 2|S|+1 available positions,
  so the two nonempty consecutive bare intervals both return to x.
  For type x in the minimal ideal, factor x through every other type
  and use that multiplication cannot increase image size on either
  side. The result does not assume a rectangular ideal.
- Lemma 5.3: `OneHole.period` is the least positive distributional
  return, or infinity. `belowPeriod_iff` matches the finite cutoff
  predicate with the printed inequality R ≤ rho_L(a). A shared
  context for two distinct powers transfers to a context shared by
  a and a^(1+k−j); one-hole substitution gives the forbidden
  strictly smaller positive return.
- Lemma 5.1: specialize the vendored balanced interchange
  cut rather than duplicating the parse traversal. Four marks imply
  exactly two at the selected subtree. Its actual reaching context
  gives precisely the original prefix/inside/suffix. The arithmetic record
  count and the complete injectivity argument are checked, including
  the empty family case.

Regressions: the one-element semigroup at the exact three-prefix
threshold, exclusion of three offsets in a two-position window, the
no-return cutoff for a singleton language, and an actual four-leaf
parse with four marks.

`CrossingAlignment.lean` identifies the three consecutive pairs,
recovers the literal pieces from exact offsets, and carries out a
typed graft at equal labels. `CrossingFamily.lean` proves `crossing_bound` (the
theorem is in namespace `P13.Crossing`), assembling the three cut
layouts, holds the other index fixed by the record, and using the
forbidden replacement for injectivity. The bound is exactly
(3N(Λ+1)^2), with no equal-length assumption on the (X_i,Y_i).

Next: Lemma 5.4. Split it into interval factor typing from Lemma 5.2,
the incidence count for active triples with a common outer pair,
and the word-distribution rewrite that exposes a crossing family.
Then discharge the site and descending-image hypotheses of the
local-period bound. Do not count the one-hole case of Theorem 2.4
or the degree-eight result as verified yet.
