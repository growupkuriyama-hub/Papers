# 40. Components of the one-hole exchange

Only proof files, coverage and regressions for Paper 13 are changed.

- `displayed_type` maps an actual displayed word to the semigroup
  anchor in Lemma 5.2, even with empty gaps. `active_triple` takes a
  list of gaps, an increasing position function and the shared
  contexts; it obtains a triple with the exact two distributional
  equivalences needed for the middle-site argument.
- `active_triple_count` counts the triples by incidences with
  r-element subsets. It bounds the number of r-sets containing a
  fixed triple using complements and cancels a positive binomial
  factor. `bound_by_outer_fibres` counts the outer pairs and combines
  both inequalities to get the printed coefficient (3\binom r3)
  times the per-fibre bound (with room for the (n≤r) case).
- `guarded_blocks` makes the left-to-right argument explicit: the
  leading z of the next piece is used as a fixed guard, and the
  final z remains. `middle_sites_bound` feeds the resulting accepted
  and forbidden single-index changes into Lemma 5.1 to obtain
  (3N(5Λ₀+E+1)^2). No observation test is needed in the shared
  contexts. The result still requires the stated distinct powers
  bound, provided here by the period cutoff in Lemma 5.3.

Remaining for Lemma 5.4: encode each active sorted triple of actual
sites as a three-element finset and each outer pair as a two-element
finset. Restrict the middle-site predicate to one fixed pair; map it
injectively to the middle indices and choose the two guarded factors
and their length margins from the displays. Use
`Finset.orderEmbOfFin` for each r-element subset, and
`Fintype.equivFin` to enumerate each finite middle-site fibre.
Connect the cover, outer pair and lengths to the three checked APIs.
Then attack the actual site construction, the local-period descent,
and the one-hole completion. This checkpoint does not certify
Lemma 5.4 end to end or the one-hole main theorem.
