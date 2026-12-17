# Actual shortened minimal-ideal alternative in one power

- `CFGPartBounds.lean` turns any literal partition of the original
  yield into a bounded alternative per piece and a genuine derivation
  for every mask. The original pieces are recovered exactly from
  their lengths and the unchanged word; they need not be subtrees.
- `LocalPeriodTripleCuts.lean` applies that interface to cells with
  three pieces. It shortens any selected cell's middle while keeping
  both side copies and the outer context completely unchanged.
- `LocalPeriodCellInstall.lean` proves the exact corner product and
  strict length decrease for the selected cells. In an actual
  typed-shortest parse containing (A^{r|S|(H+3)}), a uniform corner
  exponent (r>0) gives a derived strict alternative whose type is
  an idempotent in the minimal ideal and absorbs the original
  idempotent on both sides. The proof uses (F) and holds when the
  height bound used to define (H) is larger than the local height.
- The smoke tests include alternating cell masks and an actual
  derivation with its cells split at literal coordinates.

Next: ensure the requisite run of whole copies exists inside one
chosen long framed site, transport its alternative to the remaining
members, and join the constrained site/gap replays to the three
distance-code witnesses. Add the signed-sum selection and record
count afterward. This is not the full revised Lemma 5.3 or degree 30.
