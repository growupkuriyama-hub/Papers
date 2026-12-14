# Checkpoint 106: checked head outcomes and blank length bank

Target: provisional-final Paper 13 at `eba36a2d71f91c1d87789194d2d67562c5e8165f`.

- The physical head pair links its second routine only on a successful
  first move. A first-head boundary failure does not touch the second
  recorded address; a second-head boundary failure has its own exit.
  Exact first-exit and all-prefix trace proofs cover both cases.
  The linked prepared tick now matches the rejecting ordinal as well
  as the valid successor. The executable tests exercise both failures
  and reject a deliberately wrong observation of the skipped move.
- The necessary blank length-initialization routines derive from the
  existing Paper 11 sources at `423d070a98977057f521e7e21aedd6e48a81697d`, the base of this
  checkpoint. Seven modules and the length-bank tests are copied
  under Paper 13 with its local imports. The immutable 211-file
  snapshot is untouched, and no sibling paper is a build dependency.
- The actual blank-start execution computes the original input length.
  For any fixed power-of-two number of register columns, the resulting
  tape satisfies the real register ALU's `Rows` predicate and delimiter
  contract. Column zero contains the length; every other column
  contains zero. The width is exactly the bit width of the input
  length, including zero on empty input, and all physical prefixes
  satisfy the stated logarithmic bound.
- This does not yet connect the initializer to the source tick. The
  bank still needs sufficient padding and populated source fields.
  Serializing the successor, interpreting implicit graph cells, and
  linking the counting machine remain separate proof steps.

Verification: standalone build, 102 executable regression files, and
1,482 axiom inspections passed; no warnings or placeholders.
