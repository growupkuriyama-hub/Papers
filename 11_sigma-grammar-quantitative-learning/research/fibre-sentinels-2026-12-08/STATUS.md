# Status: repeated-seed sentinels

Base main: 45c9851c8a950a55266b3af88a7f5bd8da4b07d6 (PR #281). Manuscript and Lean unchanged.

## Checkpoint 5

- PROVED: sentinel shortening and all rectangular-group minima, including arbitrary rectangular band plus unit.
- PROVED (conditional): factorable used sandwich entries suffice for nonrectangular minima of the specified form. Factorability is testable by propagation on a bipartite graph; no such graph needs to be known to the learner.
- CHECKED-FINITE: 24,000 sentinel arithmetic tests, 723 off-path pieces, 5,100 rectangular S3 checks, 1,348 nonrectangular cochain checks, 30 small doubling grammars. Two runs agree. See FINITE_CHECKS.log and check_sentinels.py.
- OPEN: nine-element nonrectangular Rees C2 monoid with all reset pairs occurring. Synchronizing several replacements aligns whole type but has not shortened the internal gaps.
- Next: Japanese report, final audit, and GitHub integration. Native branching is outside these word/unary results.
