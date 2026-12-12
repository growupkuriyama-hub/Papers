# Selected binary work bits and revised word-proof audit

## Latest manuscript, 2026-12-13

The active source revision introduced in PR #440 (math source
`299f392633dfec76888b14371a08b14ca547eb1c`) replaces the local
return/period proof and sharpens the printed evidence degree to 30.
Coverage of the individually pinned December 12 baseline is not a
claim of complete coverage of these replacements.

- Checked: the simultaneous returns conclusion of Lemma 5.1 in
  `MinimumSimultaneousReturns.lean`. For anchors in the minimal ideal,
  among at least `|K|²+1` prefixes the two prefix products repeat at
  a common pair of cuts. Each intervening bare interval retracts to
  its initial anchor, for the original and the replacement gaps.
  The specialized fact also handles the convention that every
  anchor is written as a product (u_i f v_i) with (f in K).
- Checked, conditional: `LocalPeriodDegree.lean` converts the two
  final numerical inequalities of the new counting argument into the
  desired (O(PQ^2)) period bound, with (P=N^3T), (Q=NP^2).
  The arithmetic gives (N^{17}T^5), degree 27 for the local estimate
  when (N=O(\Gamma)) and (T=O(\Gamma^2)), and 28 after the
  minimal-ideal lift. The existing evidence lemma adds two degrees
  to a representative-thickness estimate. This does not discharge
  the hypotheses of the new proof of degree 30.
- Still open in the formal audit: the new arbitrary-interval
  local-period lemma (5.3), its marked-cut counting and exchange
  argument, and the end-to-end derivation of the new explicit degree.
  Prioritize exact parser/derivation interfaces and check the two
  hypotheses of `period_arithmetic` against the printed argument.

## Standard binary tape extension

`TwoTrackRegisterShift.lean` proves the first-exit specification,
time bound, and space bound for a little-endian register left shift
with a returned high bit. `TwoTrackSelectRegisterBit.lean` implements
indexed read by consuming a dedicated counter initialized to
(W-1-j). It returns bit (j), clobbers only the chosen counter and
destination columns as stated, and preserves the remaining bank and
input position. The bound covers the actual transition prefixes,
not just the abstract arithmetic endpoints. The executable checks
exercise all four bit positions and a wrong-bit negative control.

Still open: indexed write and the actual finite-control evaluator of
the virtual matrix on the source machine's original input. The
blank-tape explicit-graph result and the mathematical virtual input
do not yet imply a literal fixed-binary-tape proof of general
`NL = coNL`.
