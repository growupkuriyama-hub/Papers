# Polynomial physical witness time for the whole countdown walk

Base: main after PR #417. Only the Paper 11 formalization changes.

`arcBoundaryCost` and `advanceCost` combine the verified selector, copy, input lookup and register handoff costs, uniformly over input position and legal vertices. `countdown_costed` carries the explicit budget `r*(arithCost W+advanceCost n W+1)+2*arithCost W` through the real recursion. `compiled_walk_time` proves the exact acceptance equivalence with a successful witness bounded by four times that budget in actual binary steps. The prepared bank bound is shared across all prefixes; the earlier exact theorem continues to exclude spurious accepting traces regardless of length.

Scope: this is a bound on an accepting witness, not on all failed or arbitrarily padded branches. It does not claim the counting algorithm is already implemented. Next connect the blank initial tape and header, and construct the physical survey/controller using the exact walk as a subroutine. The implicit configuration graph still needs a physical local evaluator.
