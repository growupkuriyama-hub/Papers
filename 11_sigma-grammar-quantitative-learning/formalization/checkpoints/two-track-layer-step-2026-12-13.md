# Commit one verified next layer and test the physical stopping depth

Base: PR #435. Only Paper 11 formalization changes.

The complete layer transition resets the outer query and count, calls the real checked round, copies its certified count into the prior register, increments the live depth, and returns to the payload origin. Every bounded return has the new layer's exact count and depth and retains the source; a bounded return exists under the correct prior-count invariant. A separate physical guard copies the dimension into scratch, decrements it to N-1, and compares it to depth. Its return flag exactly tests equality while leaving every other column unchanged. Native tests for the real layer start with dirty counters, check committed depth/prior, and reject an incorrect guess; the guard tests matching/nonmatching depth and the N=1 edge case.

Next: repeat the verified layer command until this guard returns true, preserving the invariant at every iteration and proving termination/existence by the decreasing difference N-1-depth. Then feed the final count to the returning absent-target survey. A true blank start and the implicit input evaluator are still separate obligations.
