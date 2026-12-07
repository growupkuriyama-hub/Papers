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
