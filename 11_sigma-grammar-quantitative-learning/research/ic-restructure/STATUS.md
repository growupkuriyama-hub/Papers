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

## Step 2 checkpoint: transport experiments
- CHECKED-FINITE: all qualifying two-state orbits tested at n=1,2 with
  the exact least candidate pair, short padding, and up to two anchors
  of each allowed state. See census/transport2.csv.gz and the log.
- REFUTED (stronger, naive transport assertion only): replacing each
  letter of W_n by arbitrary noncommuting neutral contexts and a reset
  does not preserve substitutability; the n=1 AND witness is explicit
  in census/TRANSPORT.md. H(B) itself is existential and remains open.
- Three-state transport is running; next scrutinize cyclic observers
  and design finite, syntax-level synchronization requirements.

## Step 6 (independent, completed ahead of classification gates)
- PROVED: fixed k,b admit polynomial expanded-data decomposition,
  membership, exact reconstruction and per-prefix text-learner time.
  Proof: proofs/poly_time.md. Edge/stem marker chains handle coincident
  cuts and zero-cost primitives. LG is used for the evidence bound,
  not the update-time bound. No compressed-input claim.
- ALT 2011 publisher abstract checked; full Lemma 3 not independently
  accessible in that preview. Implementation proof is self-contained
  and does not claim novelty of polynomial stub enumeration.
