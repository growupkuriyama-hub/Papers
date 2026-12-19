# CP314 — Postorder savings, current edition

The theorem environment of current Lemma 4.3 (`lem:savings`) at
`374890a45bf62d927f6c9732691754c9242321eb` was compared to the same
label in the audited Stage 9 source `88ce714dc36650065b0665411e31169c2d2b0f49`.
Both languages retain the statement.

Rebuilt `P13.MCFGPostorder` with the pinned Lean 4.19.0 and mathlib and
ran `MCFGResetSmoke.lean` with warnings as errors. Named axiom queries for
`P13.MCFG.postorder_savings` and `P13.MCFG.actual_postorder` list only
`propext`, `Classical.choice`, and `Quot.sound` (no `sorryAx`).

- (a) `ResetWalk` and `Overlay.material` give actual intermediate
  derivation trees of the same root label; `ResetVisit.balance` gives
  the before/after weight equation. The local rule-excess debit and
  `debits_le` yield the interval `[0,T]` at each visit.
- (b) The theorem's finite-set cardinal inequality is
  `t.weight ≤ ls.toFinset.card * T`, including saving zero. The
  greatest-level clause gives `x ≤ k < x + T` for each `k < t.weight`,
  and maximality compares against **all** attained savings at most
  `k`. Repeated zero changes do not inflate the set cardinal.
- (c) Frontier mass counts fixed shortest subtrees currently installed,
  including the final replacement. The estimate is `t.height * T`;
  restricting to the parse-height bound `H` gives the printed `HT`.

This is a targeted rerun, not a full-paper result. The next structural
step on this branch of the proof is the current `lem:equal` and the
use of the finite number of records in the two-hole completion bound.
The other active branch is the native tuple-operator correspondence
from CP313. No changes to the manuscript, proof statements or PDFs.
