# 41. The one-hole exchange lemma

- `displayed_interval` isolates a pair of distinct displayed sites:
  its actual substring is a positive z-leading factor followed by
  the final z. Its factored length is at most the original display
  length (contiguous sublist, nonnegative word lengths).
- `DisplayWitness.hits` selects an active triple from any indexed
  display of the required size. The two actual factors have the
  appropriate distributional equivalences and length margins.
  Monotonicity of the site positions is only needed for indices in
  the display, not for artificial padding.
- `fibre_le_middle` removes the common two-element outer pair from
  the three-element active subsets. The remainders are singletons
  of real middle indices, and attaching the pair recovers the
  original subset. This is the missing fibre comparison.
- `exchange_bound` uses the ordered enumeration of each r-subset,
  where r = 2*card(S)+1. Each actual outer pair has one common
  context; the guarded crossing bound applies to the associated
  finite middle sites. Combining it with the incidence inequality
  yields the exact coefficient 9*choose(r,3)*N*(5*Λ₀+E+1)^2.
  The supplied forbidden common contexts are exactly hypothesis
  (a); a stronger bound on the distributional period is not assumed.
- `shift_integer_sites` proves that shifting integer coordinates
  to natural coordinates preserves every positive spacing.
  `sites_span` checks the last-minus-first diameter bound. The
  regression uses coordinates that straddle zero.

This completes Lemma 5.4, not the one-hole completion theorem.
Next: Lemma 5.5. Use the vendored actual interval cover/replay
(`P11/CFGIntervalLots.lean`, `P11/CFGCertifiedTiles.lean`) and
periodic slice/rounding lemmas (`P11/LocalPeriodSamePhase.lean`).
Count large binary nodes in the covered interior with the
threshold/forest inequality; then prove same-label, same-phase
length equality by Lemma 5.3, not by the old typed-shortestness
hypothesis of Paper 11. Select alternate nodes of the largest
group and account for the two protected outer copies. Proceed to
the strict image-size descent and the one-hole upper bound.
