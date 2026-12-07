# I&C Stage 2: status

- Base: main `02f44d5` after Step 0 (PR #250). The single bilingual
  scope sentence uses XOR plus a constant-zero reset: XOR by itself
  has no mergeable off-diagonal pair. Stage-one report, proofs and
  census are now on main; author prompts and source branch preserved.
  Bilingual alignment passes. No further manuscript edits authorized.
- Read: Followup 3, current pair graph/rank-zero/parser results,
  stage-one classification and cut notes, 02-v3 isolated-letter statement.
- Step 1 / Gate A: PROVED finite exhaustive *algebraic* reduction in
  CASES.md, not an exhaustive syntactic lower-proof reduction.
  PROVED fresh-leaf padding transfer; REFUTED without freshness
  by an explicit binary XOR two-tree example. CHECKED-FINITE:
  4,788 two-tree padding tests in experiments/padding.log.
- In progress: Step 2 XOR/reset audit, two-leaf AND/OR, other arities;
  Step 3 cyclic upper and finite counterexample search. No verified
  arbitrary rank-one classification. Next: close or delimit these
  slices, then write T2.md and final report. Do not update the
  skeleton unless the entire theorem is proved.

## Step 2 checkpoint: affine branching with a unary reset
- PROVED: actual XOR/XNOR and an actual unary constant, including
  ambient anchors obtained by fresh-root inflation.
- PROVED: affine terminal of arbitrary arity with at least two
  essential coordinates and an actual unary constant. The proof
  separately handles the colliding padding leaf via the compact
  witness's singleton plug invariant, not an unrestricted transfer.
- CHECKED-FINITE: all six binary anchor interpretations at levels
  1 and 2, sorts 0/1 and both fibres. Independent implementations
  agree at level 1; broken-language controls succeed. See
  proofs/xor_reset.md, proofs/xor_padding.md, and experiments/.
- Remaining: two-leaf AND/OR, nonaffine framed minors, and affine
  reset available only as a branching frame, among others.
