# Status: guarded periodic fibres — 完了（今回分）

Base main: d76e423c6800383909ee24b01129575e4adfeed9. This checkpoint adds only research notes and finite checks under Paper 11. No manuscript, translation, Lean, archive or submission changes.

- **PROVED:** full F iff polynomial for all finite word typings with group minimal ideal, including every finite zero semigroup. Triangular matrix units are proved directly as well. The standard unary left-regular realization inherits the result.
- **PROVED:** bounded guarded-defect shortening; polynomial bottom finishing for arbitrary minimal ideals once short outside representatives are available; full F under local minimal-group separation, characterized by rectangular-group minimum plus single row/column images for outside idempotents.
- **CHECKED-FINITE:** 1,299 onto typings in the group-minimum census, guarded threshold controls, 10,000 exponent checks, and 3,000 bottom-anchor cases. Reproduction commands and output in REPORT.md and FINITE_CHECKS.log.
- **OPEN:** the outside unit type in \(R^1\) with \(R\) the \(2\times2\) rectangular band; earlier thickness obstruction and the now-explicit row/column guard failure apply only to methods. Native fixed branching is out of scope.
- **Resume:** start with LOCAL_GROUP_SEPARATION.md §§1–3 and REPORT.md's last section. Prove or refute a multitype guarded-code lemma for the unit type using the first and last reset coordinates. The existing proof needs type equality in the borrow and period steps, not only at the whole sentence. Do not weaken that requirement accidentally.
