# Checkpoint 222: Stage-5 one-source rule thickness is executable

Manuscript target: Stage 5, PR #707, `b0f324b9`. Compare Lemma
2.4(b) and Corollary 8.1 in both editions. No changes to either source.

* `unmarkedMinima` translates each original rule to its head,
  ordered child occurrences and literal cost. Both directions
  preserve the exact length. A single unmarked chart on the
  supplied (|V|)-element nonterminal inventory computes all
  (mu(X)), verified by `unmarked_minima_exact`.
* `dependencyTable` uses one zero-cost seed at the start, and
  a unary weighted rule for each actual dependency edge. Its
  weight is the computed nonnegative (delta(pi)). A single
  execution computes all source distances. The two translations
  in `dependency_distances_iff` check literal paths in both
  directions and correctly allow zero-cost cycles.
* `batchThickness` builds that pair of rows once, then takes the
  maximum of (mu(S_0)+operatorname{dist}(S_0,A)+delta(pi)).
  `batchCost_iff` checks every rule and every threshold, and
  `batch_thickness_eq_marked` independently equates the
  result to the original per-rule marked-bit algorithm.
* `stage5_inclusion_correct` actually calls the new batch
  calculation, retains the manuscript's floor of one, and
  decides the same promised one-sided inclusion.

The executing smoke has a productive zero-cost cycle, parallel
arcs of different cost, a rule with duplicate children and a
longer marked literal rule. It checks the two unmarked minima,
the shortest distance and marked uses with exact costs 2 and 3.
The two chart values and their semantic connection are checked
here. An explicit operation and bit debit for the new combined
algorithm is a separate next checkpoint, not the old marked debit.
