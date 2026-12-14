# Checkpoint 243: full regression and cumulative axiom audit

The current proof source for this verification is checkpoint 242,
main `b8735f006efdc40b882ecb57b85906105b63e475`, with the same
formalization tree after the PDF-only refresh `eb465df1`.
The English and Japanese mathematical targets remain at source
`423ea732`. Their numbered rosters contain 59 items including
definitions and examples; all 52 mathematical claim numbers and
labels match the coverage table.

| Gate | Checked result |
|---|---|
| Lake project | Standalone `lake build P13` passed through checkpoint 242; Lean 4.19, mathlib `c44e0c8`. P11 source is the local frozen copy in this project, not a sibling Lake project. |
| Baseline regression | All 216 smoke files enumerated at checkpoint 239 passed. |
| Current additions | All three new smoke files through checkpoint 242 passed at the exact checkpoint-242 formalization: prepared graph query, implicit graph record, canonical graph writer. |
| Changed graph path | The earlier graph bit, Fleischer--Jack payload loop, Proposition 9.2 core and diagnostic machine smoke files were rerun successfully at checkpoint 242. |
| Coverage of the suite list | The union of those 216 and three file names is exactly the 219 current smoke files. These were verified by a continuing regression run and explicit targeted rechecks, not by claiming a single clean rerun for every intermediate merge. |
| Cumulative axiom audit | All 2,468 named checks in the current `Audit.lean` passed; no `sorryAx`, error or warning. |
| Frozen snapshots | All 211 hashes in `snapshots/paper11.sha256` passed at checkpoint 242. |

Verification commands: `lake build P13`; `sh check.sh` with the
continuing suite plus explicit `lake env lean -DwarningAsError=true`
on the listed new and affected files; `sha256sum --quiet -c
snapshots/paper11.sha256`. No manuscript or PDF was edited by the
formalization work.

This clears the build/regression/audit gate. It does **not** clear
the remaining mathematical closure gate: the independent standard
DFA-emptiness completeness and logspace-composition premises of
Proposition 9.2 are still explicit. Checkpoints 240–242 verify
the real writer on canonical explicit graphs, the reusable
physical writer given a protected record reader, and the exact
implicit record and bank specification. They do not yet implement
that record reader from an arbitrary input program's configuration
graph on the physical machine.
