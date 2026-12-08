# Status: phase-return shortening — 完了（今回分）

Base main: af7ae42b0c2723b25a9d89dab305781c0d5d018e (PR #283). Only new research files, no manuscript, translation, Lean or submission changes.

- **PROVED:** all fixed expanding substitutions, including reducible and nonuniform graphs, and non-erasing systems with a reachable returning prefix/suffix. These have polynomial pure representatives with heterogeneous short-exit types.
- **PROVED:** arbitrary level-varying uniform width two has a quasi-polynomial pure bound; alternating bands refute a linear-density assertion for every fixed return window along one first-child spine.
- **PROVED:** fixed wrapped duplication such as A→BAAB and B→B has a polynomial bound using bounded gaps and the wrapper gcd.
- **CHECKED-FINITE:** 4,746 ordered returns; 4,672 prefix packings (2,459 nonuniform); 7,993 width-two packings; 10,000 wrapped arithmetic/geometry controls. Two runs agree.
- **OPEN:** polynomial width-two bound, unrestricted nine-element classification, arbitrary CFGs and native branching.
- **Resume:** REPORT.md, then WIDTH_TWO_LIMIT.md and WRAPPED_DUPLICATION.md. Try multi-band codes that cross switching levels with a slot-aware splicing record; do not assume linearly many fixed-window returns.
