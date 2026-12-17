# Consolidated tree-grammar research

Paper 11 is the active TCS manuscript. This archive is not a second submission.

| Item | Archive | Source checkpoint |
|---|---|---|
| Former Paper 10 in its entirety, including both manuscripts, reviews, data and formalization | [paper10](paper10/) | `83a6222b93d0daee3bec248bef7d384f443acf71` |
| Verified I&C manuscript branch, English/Japanese and working files | [ic-verified](ic-verified/) | `3ae730eba44e90e51e531c8d219724e6311cc1d4` |
| I&C stage 2 proofs, reports and tests | [ic-stage2](ic-stage2/) | `58fb6a4c065fbbf06d61568230ba1772a7b61282` |
| I&C stage 3 proofs, drafts, reports, tests and booklet | [ic-stage3](ic-stage3/) | `5748488f063588ebfc78cec1b412d1927662f0c4` |
| Exact bilingual TCS manuscript and submission files before consolidation | [tcs-before-consolidation](tcs-before-consolidation/) | `83a6222b93d0daee3bec248bef7d384f443acf71` |

The Paper 10 Git tree is moved byte-for-byte; the original root-level
directory is absent, rather than containing a stub (Git does not track empty
directories). To restore its original layout in a separate branch, use
`git restore --source=83a6222b93d0daee3bec248bef7d384f443acf71 -- 10_tree-grammar-observer-complexity/`
from the repository root. An archived relative link or script that expects its
original layout can also be run in a worktree of the pinned source commit.
Historical branches, review records and commit links have not been deleted.
