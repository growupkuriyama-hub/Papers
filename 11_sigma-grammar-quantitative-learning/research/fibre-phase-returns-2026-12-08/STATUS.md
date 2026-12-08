# Status: phase-return shortening

Base main: af7ae42b0c2723b25a9d89dab305781c0d5d018e (PR #283). Research only.

## Checkpoint 3

- PROVED: any reachable prefix/suffix return phase suffices; hence all fixed **expanding** substitutions (even nonuniform/reducible) and non-erasing substitutions with a reachable branching sink. Ratio comparison to the sink is unnecessary: its actual exponential-in-level length bounds the height unless a small global period is already found.
- PROVED: level-varying width-two fixed arity gives a quasi-polynomial upper. A layered two-phase example refutes a linear-density claim for any fixed-window first-spine return count, not a polynomial evidence bound.
- OPEN: grammar families without extreme returns (e.g. A→BAAB, B→B); arbitrary variable-width CFGs and the full nonrectangular nine-element case.
- Next: attack the wrapped duplication example and run finite regression of ordered returns and bad runs.
