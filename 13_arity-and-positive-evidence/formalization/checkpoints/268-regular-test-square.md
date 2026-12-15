# 268 — The regular-test square, graph correctness

Manuscript: Stage 9, bilingual source baseline 88ce714, unchanged at main
8399d189. This checkpoint verifies the graph reductions in the proof of
Corollary 2.10, not yet the metered decision procedure.

- (i) is reachability of an ordered accepting/rejecting pair; this excludes
  the diagonal and thus forbids the empty reset witness.
- (ii) is reachability of any diagonal vertex along edges preserving the
  SCC of the second coordinate. The proof appends a return path within
  that SCC; unrestricted mergeability does not suffice.
- (iii) is internal labelled branching in the square SCC. The first
  differing labels of equal-length loops give the branch; reverse direction
  concatenates two loops in opposite orders and cancels their common
  prefix to prove distinctness. Parallel edges count.
- The combined equivalence uses the same word action as ThreeBlockDFA,
  with condition (c)'s ordered acceptance and positive word witnesses.

Lean 4.19 compiled the new module and smoke file with warningAsError=true.
The smoke file checks parallel internal edges and both sides of the SCC
restriction (including a merge without a return). The three named audits
contain no sorryAx. The manuscript and PDFs are untouched.

Next: wire these predicates to finite graph construction and the existing
DFS routines, ensuring the per-label SCC scan and the SCC-filtered reverse
search are actually metered. Also pending: revised learning/fixed cap and
Boolean emptiness alignment; full fresh compilation, bilingual inventory
and audit for this revision.
