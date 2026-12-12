# Executable word reconstruction and learner membership

## Certified

1. The finite compiler enumerates both cuts of every factor occurrence.
   Its observed factors and complete pairs of exterior contexts agree with
   the mathematical definitions, including when the datum is empty.
2. The compiler keeps one label per factor and uses unit rules for
   the typed shared-context edges. A proof transports parses in both
   directions between this finite table and the quotient grammar of the
   manuscript. In particular, a chain of shared-context edges and a
   single direct edge are not confused, and the raw table may contain
   cycles without creating unjustified parses.
3. The span chart provides the actual Boolean decision for arbitrary
   finite data K and query w, without a membership assumption. The
   resulting first-repeat learner has the previously verified syntactic
   convergence and a cheapest-repeat lock with actual cost |w|+1.
   Theorem B's explicit 3d_s+4 evidence bound is instantiated for this
   executable learner; no membership oracle is left in its statement.
4. The total number of factor occurrences is at most the square of
   the combined sentence cost (the number of letters plus one per
   datum). If B is the data/query budget, the span universe contains
   at most B^4 cells and the enumerated clauses at most
   (|A|+3) B^9. A metered version of the same saturation loop has the
   same output and at most (|A|+3) B^13 clause visits. The latter
   bound is also proved on an actual update prefix by bounding the
   stored data code by the words seen so far.

## Limits and next steps

The degree-13 meter charges a visit to a clause, **not** the cost of
its elementary operations. It neither certifies a polynomial clock
time nor measures table construction, list equality, type evaluation
and update overhead. To finish the polynomial update-time assertion,
define the primitive cost model and charge those steps against the
finite inventories above. The learner's semantics, locking and
evidence bounds no longer depend on an external membership interface.

Full build, 42 warning-as-error smoke files, and full axiom audit.
The new executable regression file tests unseen acceptance only when
both the type and two-sided context match, empty data versus an empty
datum, and the first-repeat rebuild with a subsequent inert repeat.
See [the build log](executable-word-learner-2026-12-12.log).
No manuscript or PDF changes.
