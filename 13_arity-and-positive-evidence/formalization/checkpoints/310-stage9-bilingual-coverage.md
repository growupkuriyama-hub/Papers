# CP310 — Statement-to-proof reconciliation against Stage 9

Both active TeX include trees and the new coverage table agree on all
44 numbered entries (37 mathematical statements, three definitions,
four examples). `tests/check_stage9_roster.py` checks the inventory and
ordered labels; the written crosswalk records the mathematical proof
correspondence rather than treating a label match as a proof.

The audited formalization input was main commit
`29d884cc16303f8214b7be4fa0dd004a210ed62c` (#812). No Paper 13 TeX differs
from `88ce714dc36650065b0665411e31169c2d2b0f49`; no Paper 13 PDF differs
from `75ac695eb24b96661fb637d6234b44805dc51871`. A targeted rescan
from the aggregate import was prepared for the Stage 9 changed routes,
and the package build and all 211 immutable snapshot checks pass. Two names
in that standalone rescan needed namespace corrections; the rerun is
recorded in CP311.
Time/measurement interfaces are explicitly stated in the crosswalk.

The full regression and historical audit reruns on #812 are underway;
no closure claim is based on their partial output. Next: record their
verified exits and freeze the final Stage 9 audit checkpoint.
