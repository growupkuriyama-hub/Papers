# Checkpoint 33: preserve slot and run identities in a common catalogue

- Parsing the actual flat split into its original marked slots
  uses one row for a fixed word and three for an open run.
  Leading and trailing protected rows consist exclusively of
  literal tokens. Empty protected factors do not create holes.
- Select exactly the run interiors containing components. The
  selected catalogue is nonempty for a positive-dimensional
  subtree with one occurrence per component, and its length is
  at most that dimension. Its order is independent of reset stages.
- In catalogue order the head budgets construct actual original
  typed-slot occurrences without any supplied ordering proof.
  Equal block names in different positions do not merge slots.
- Evaluating the same prefix/run/gap schedule with any fillings
  spells the corresponding reset word. Untouched pieces are
  frozen, legitimately, rather than treated as new variables.
- The regression starts from a flat tape spanning two observer
  slots with a run, an empty factor and a literal separator;
  it reconstructs the ordered catalogue and the shared schedule.

Next: combine the exact local run plans with the catalogue and
the indexed residue tuple to inhabit RunStage in this frame.
Then apply the finite-record comparison to all actual resets,
and finish the marked-node/witness-length bound. Do not claim
Lemma 4.5 or Theorem 2.4 complete yet.

Standalone: 29 smoke files, 239 audited declarations, no sorryAx.
