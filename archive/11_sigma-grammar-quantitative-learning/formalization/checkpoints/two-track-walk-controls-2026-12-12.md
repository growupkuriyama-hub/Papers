# Countdown-walk local guards and finite driver checks

Only Paper 11 formalization files are changed.

`TwoTrackWalkControls` defines a countdown walk controller on a fixed 8-column bank: 0 target, 1 zero, 2 vertex count, 3 current vertex, 4 probe scratch, 5 selected vertex, 6 selection scratch, 7 remaining steps. The arithmetic guard detects zero by borrowing off a zero column. A nonzero counter is decremented by exactly one; other columns are retained. The last comparison witnesses equality of the current and target numeric values. `exact_walk_iff` proves that a graph encoded with its identity edges admits a length-exact walk exactly when the indexed at-most-fuel walk is possible.

The executable `walkDriver` has three command sites: decrement, advance, and compare. The first tests the counter and branches to compare on zero and advance on nonzero; advance updates the current register and jumps back. Its physical regression runs at budgets 0, 1, and 3, including wrong-target and no-edge rejections. **Its whole-driver acceptance theorem remains open**: these tests and the local guard/advance proofs are not that theorem.

Next: instantiate `CommandLoop.Refines` for decrement/advance/compare. Use `indexed_advance_iff` on `graphInput (graphArc A)`; relate all finite physical choices to `ExactWalk`; prove the all-prefix space and time bound for the resulting walk. Then integrate the survey/count/layer logic and blank-tape header preparation. For boot: the header originally stores length in column 0 and target in column 4, so copy target to column 0 before using column 4 as the graph probe. The implicit configuration graph still requires physical computation of its adjacency on the original input. The independent NL = coNL formalization is not complete.
