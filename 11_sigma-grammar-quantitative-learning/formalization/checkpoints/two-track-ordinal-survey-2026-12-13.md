# An exact count-only ordinal survey on the binary work tape

Base: PR #424. Only Paper 11 formalization is changed.

The three-command controller implements the full ordinal loop on the prepared sixteen-column survey bank. It decrements the pending ordinal, skips or runs the physically checked inclusion at each candidate, and compares the accumulated count against the caller's expected count at exhaustion. Proof covers arbitrary bounded accepting choice words and realizes every abstract count-only survey. The all-prefix space bound is inherited exactly from the physical command composition.

The count-only specification deliberately permits a smaller claimed count: it is possible to accept exactly when the expected count is at most the cardinality of the reachable layer. This lemma also excludes compensating for an unreachable or skipped vertex by duplicating a reached one. The native regressions cover a successful inclusion, an uncertifiable ordinal, an unattainable requested count, and the valid empty subset.

Next: compute the per-candidate test (target equality and adjacency), then use the certified previous layer size to make the final flag or exclusion test exact; wire the checked rounds, the blank start and implicit graph adjacency. This is not the full nonreachability machine and does not establish standard NL = coNL on a fixed binary tape.
