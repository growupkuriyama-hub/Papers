# I&C Stage 2: 完了

- Base: main `02f44d5`, Step 0 only ([PR #250](https://github.com/growupkuriyama-hub/Papers/pull/250)). Stage 1 notes and census are on main, author prompts and source branch preserved. One aligned sentence explains that the rank-zero sufficient condition is not necessary (XOR **with** an affine reset), and both PDFs were rebuilt. No further manuscript, appendix skeleton, or formalization edits.
- **Gate A:** PROVED exhaustive finite *semantic* case split (CASES.md), not a complete syntax transfer for grounded higher-arity minors. Fresh-pad transfer is proved; same-leaf transfer is refuted by an explicit XOR example.
- **Gate B:** PROVED lower bound on every affine non-LG/noncyclic observer, including native high arity and branching or same-symbol resets. Some nonaffine slices also close. The general nonaffine lower implication, including exact-two-leaf AND/OR, stays CONJECTURE. REFUTED: every all-good anchor in the rigid-maximal split-close code; no refutation of the actual evidence bound.
- **Gate C:** PROVED full cyclic upper, including sole negation, two reset colours, all fixed ranks of constant branching, and rank-one side cuts. The final section of proofs/cyclic_upper.md is authoritative. Independent audit caught and repaired a length/seed stopping-rule gap; see proofs/audit_cyclic_upper.md.
- **Step 4:** PROVED complete T2 on affine signatures. Original T2 remains a CONJECTURE only because of the remaining nonaffine lower cases. See T2.md and REPORT_stage2.md. No T2 upper counterexample was found.
- **Step 5:** Not triggered: no SKELETON.tex update unless the entire T2 is proved. No submission, arXiv posting, external contact or purchase. Everything after Step 0 stays on the research branch.
- **Next:** attack a genuinely different AND/OR code, changing closing-tag geometry rather than just the anchor; then audit how to synchronize nonaffine fixed-sibling minors beyond the proved fresh-padding case. Alternatively, if the author chooses the narrower I&C scope, edit around the completed affine classification and the general cyclic upper rather than advertising universal T2.

## Checkpoint history (older scope statements superseded)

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

## Step 3 adversarial checkpoint
- CHECKED-FINITE: three cyclic searches completed. 392 unary schemes
  that passed both sorts at n=2 failed at n=3; no pass among 4,188
  constant-binary two-fibre cases at n=2; 181 alternating-role
  successes at n=2 all failed at n=3. Regenerate from
  experiments/cyclic/README.md. Not an asymptotic claim.
- PROVED: distinct same-type pure powers cannot share an accepting
  environment in a finite target (would pump). REFUTED as a lower
  witness: the specified uniform padded unary scheme with bracket
  reset fails by level four, with an exact certificate; checked on
  648 settings. This does not refute the cyclic upper bound.
- Theory in progress: exact reduction for U1; branching one-colour
  case is being reviewed. U2 remains open.

## Step 3 theory / Gate C
- PROVED: if the sole permutation is unary identity and every
  positive reset has one common constant value, cyclic rank-one
  evidence is polynomial, even with constant branching symbols.
  Self-contained seed/counting argument and explicit monadic
  off-spine plug splice: proofs/cyclic_upper.md. It adapts, but
  does not assume, the unpublished 02-v3 isolated-letter theorem.
- PROVED, conditional reduction only: U1 can alternatively
  import 02-v3 via a fixed literal leaf slice and controlled
  production-occurrence thickness.
- PROVED: in the remaining colours/parity cases it suffices
  to bound pure permutation-context representatives. The
  constant-type context and ground cases then follow.
- REFUTED: merely merging reset types preserves substitutability.
  Explicit witnesses for two colours with identity, and for
  negation with one literal reset. Equal-parity seed positions
  repair the two-seed step but not the ancestor shortcut type.
- Gate C: partial U3 proved, remaining U2/U3 open. No counterexample
  to the proposed upper implication, and no claim that raw
  typed thickness is generally small.

## Step 2 checkpoint: direct essential projections and branching reset
- PROVED on an arbitrary original signature with a terminal of rank
  at least two inducing projection or negated projection on one
  essential coordinate, including when only one leaf value is named.
  The proof treats all inactive orientations, homogeneous tags and
  the fresh-root base. CHECKED-FINITE at n=1,2 in three realizations,
  both sorts and targets, with broken-padding control.
- PROVED: an actual constant branching terminal also supplies the
  reset for any affine terminal with at least two essential inputs;
  use all reset orientations, including at its tag atoms. Finite
  checks include binary and ternary affine instances.
- Remaining Gate B: exact-two-leaf conjunction and arbitrary
  nonaffine framed minors, plus affine reset sources without actual
  constant symbols beyond screened cases.

## Step 2 / Gate B
- PROVED: one affine terminal with at least two essential inputs
  and a dummy input supplies both the neutral spine and its own
  reset; all anchor shapes handled, including a fresh depth-one
  root. Typed cut proof and exact regressions saved. This closes
  the lower implication on all affine two-state signatures.
- REFUTED for a specific code: exact-two-leaf AND/OR cannot be
  repaired just by changing or adding all-good anchors in the
  rigid-maximal split-close scheme. Mixed anchors can repair
  parsing but collapse the output type; the structural filter
  fails already in sort zero. The actual lower-bound question
  remains open. See proofs/and_two_leaves.md.
- Gate B: incomplete for arbitrary nonaffine framed minors and
  exact-two-leaf AND/OR, not a refutation of T2.
- The broader U2 upper proof is in independent audit; current
  verified main remains Step 0 only.
- CHECKED-FINITE: bounded AND tests now have an independent packed
  implementation and complete portable quick-run log, including n=1,2
  controls and explicit rank-one failure at the smallest two heights.
- Additional affine proof files and backend logs are pinned here; the
  most general reset-interface variant is not required for the affine
  case partition.
