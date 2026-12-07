# I&C restructuring: handoff
- Baseline: `f72637a7303f90e14336f94881a6bf383ff00b28`.
- Step 0: byte-exact TCS snapshot created and checksum checks passed. Only this checkpoint is eligible for main integration.
- Next: read three mock referee reports, then carry out Step 1, distinguishing bounded enumeration from an exact test for cyclicity. Steps 1–7 and gates remain open.
- PROVED (baseline): LG upper bound and alias-extension dichotomy; native classification only on the stated minimal two-state branching signature at parameter bound 1.
- CONJECTURE: H(B) and H(C) on general fixed signatures. Neither failed parsing nor finite success decides either implication.

## Step 1 (required signatures completed)
- Step 0 merged alone in PR #248; live manuscripts unchanged.
- All three mock reviews read. Preserve their emphasis on the output-fibre
  mechanism, fixed-signature scope and an auditable replacement for repeated
  parsing proofs. No mock verdict is human peer review.
- CHECKED-FINITE: census covers all requested 2-state signatures and the
  required 3-state binary/leaf signature. 9,234 labelled tables with leaf
  fixed, including 28 non-LG cyclic cases. See census/README.md and log.
  Optional 3-state + unary run is deferred.
- PROVED: weighted finite-state algorithm decides cyclicity and finds an
  optimal noncommuting pair, with proof in census/README.md. The bound 8
  is solely for the context counts.
- Next: build and test transport; extract cyclic classifications; do not
  take finite substitution checks as proofs of H. Gates remain open.
