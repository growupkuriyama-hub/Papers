# CP307 — repeated prefix record in current Lemma 5.6

The revised proof tracks the unchanged product and the complete set
of all products with at least one change. PairSelect implements
this distinction, including exact composition under concatenation.
Equal prefix records give all three closure assertions, not just
unchanged return. `prefix_pair_exposes` lifts the two positive
idempotent powers into the typing semigroup and proves strictness
by applying the same accepting/rejecting suffix. The two absorptions
are checked independently.

The older slot theorem assumes absence of all test-preserving
strict changes. The current printed claim assumes only independent
ordinary shortest-subtree replacements. This checkpoint does not
equate the two. The remaining connections are the block covers and
greedy finite-cut decomposition, and then the final bilingual map.

Focused warning-as-error build and named axiom checks passed.
No sorryAx; manuscript/PDF unchanged.
