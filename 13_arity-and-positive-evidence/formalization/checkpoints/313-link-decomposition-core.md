# CP313 — Link/decomposition derivation core

Manuscript: `374890a45bf62d927f6c9732691754c9242321eb`. Continues
[CP312](312-dec19-restart.md), specifically the unnumbered tuple-operator
definition in §7. Manuscript and PDFs unchanged.

**Lean checked.** `P13.LinkDecomposition.same_derivations` gives both
directions of the derivation equivalence between explicit links and
decompositions and a fused test with the same input label and output
value. A fused rule expands to at most one jump followed by the
decomposition. An explicit jump becomes a tested unary identity
at its endpoint. The result neither assumes that links are transitive
nor collapses a chain to one common-context test. The smoke file tests
a rank-zero finish behind two jumps, with no direct jump from the first
to the last name.

Lean 4.19.0 accepted the module and smoke file with
`-DwarningAsError=true`. The three named axiom queries reported
no dependencies. These targeted checks do not replace the full Lake
build and regression suite. A fresh dependency bootstrap needs a
writable `XDG_CACHE_HOME`; use a cache under the build workspace.

**Next: native correspondence, not yet verified.** Instantiate the
two derivation relations with observed named tuples and length-indexed
values (e.g. a sigma type for fan-out and value). Relate native rules
to the fused test using `names_exact` and `BlockTemplateSearch.rowTable_complete`.
For a display observed in a datum, each tuple component, terminal
block and context gap is a substring of a datum. The cap
`1 + 2*(f*r+f)` allows the block-coded row; an identity has one variable
per row. `Rule.NonAdjacent` is within a row, so the identity's use of
the same child in different rows is allowed. Factor out or reuse the
identity shape/evaluation in `CappedWitnessDomains`, and prove it is a
good and enumerated template for each observed destination. Preserve
rank zero; at unrestricted cap, justify that each child consumes a
distinct terminal position of the displayed tuple. Check that
unobserved Cartesian-pool names cannot enter a reachable derivation,
raw positive starts add nothing (rank-zero exact rules suffice),
and the nullable bit has exactly the prescribed effect.
