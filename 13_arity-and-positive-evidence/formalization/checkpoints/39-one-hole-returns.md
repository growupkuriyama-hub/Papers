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
- Lemma 5.1 (partial): specialize the vendored balanced interchange
  cut rather than duplicating the parse traversal. Four marks imply
  exactly two at the selected subtree. Its actual reaching context
  gives precisely the original prefix/inside/suffix. The arithmetic
  count for a finite crossing record is checked conditional on
  injectivity, including the empty family case.

Regressions: the one-element semigroup at the exact three-prefix
threshold, exclusion of three offsets in a two-position window, the
no-return cutoff for a singleton language, and an actual four-leaf
parse with four marks.

Next: for 5.1, recover the three possible consecutive pairs of marks
from the half-open interval. Split the surrounding word into unchanged
outer material, left neighbor, whole inside piece, right neighbor,
and unchanged outer material. The lengths identify the left suffix
and the right prefix exactly. With the other index fixed, the two
neighbor words agree. Graft via the actual ParseContext, use the
forbidden single-index change, and conclude full record injectivity.
Then apply 5.1, 5.2 and 5.3 to the exchange and local-period arguments.

Follow-up: `CrossingAlignment.lean` proves the three possible
consecutive pairs, reconstructs all three literal pieces of the cut
by their lengths, and carries out a typed graft for equal labels,
offsets and literal neighbors. The remaining connection is to
instantiate the three layouts for the crossing family and use the
forbidden replacements to conclude injectivity.
