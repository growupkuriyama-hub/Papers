# I&C restructuring: 完了（第1段階）

- Baseline: `f72637a7303f90e14336f94881a6bf383ff00b28`.
- Only Step 0 was merged to main ([PR #248](https://github.com/growupkuriyama-hub/Papers/pull/248)); no live English, Japanese, or formalization files were changed. This branch contains the research checkpoints only.
- Decision: Gate 3 reached; stop the manuscript replacement because neither the general nor the complete two-state rank-one classification is proved. See [REPORT.md](REPORT.md) and the compiled English [outline](SKELETON.tex).
- PROVED: exact syntax-labelled pair criterion; cyclic rank-zero upper bound; fixed-signature monadic lower bounds on the stated slices; polynomial time in expanded prefix size at fixed parameter and rule arity.
- CONJECTURE: H(B) for arbitrary branching codes and H(C) for rank one. REFUTED: unrestricted transport using arbitrary neutral pairs, and free orientations on all closing phases in the symmetric code.
- Resume with `proofs/monadic_obstruction.md` and `proofs/cyclic_rank_zero.md`: tackle representative (not raw yield) size for exactly one unary permutation and all other positive operations constant; then tackle synchronization on the remaining binary/two-leaf cases. Do not merge research or overwrite main without the author's review of REPORT.md.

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

## Step 3 / Gate 1
- PROVED: the data-side neutral-code condition is equivalent to a
  branching (possibly parallel-labelled) internal edge in a mergeable
  pair SCC. The condition uses actual frame syntax, not just maps.
  See proofs/cyclic_pair_graph.md. CHECKED-FINITE: independent graph
  calculation agrees with the minimum-word test on all 5,164 orbits.
- PROVED: at two states, non-LG cyclic observers are exactly those
  with one unary permutation symbol and only constant branching
  operations. At three states there are cyclic observers with a
  nonconstant branching operation.
- PROVED: cyclic observers have a polynomial rank-zero typed-thickness
  (hence evidence) bound at every finite carrier size. They cannot have
  a relative conjunctive context. See proofs/cyclic_rank_zero.md.
- Gate 1: the naive transport implication is false, but H(B) and
  monadic H(C) are not contradicted by these experiments. Refine H
  using the exact pair-SCC condition; synchronization is still an
  extra proof obligation. 02-v3 read only; its isolated-letter proof
  does not yet lift to the full monadic cyclic case.

## Step 4 checkpoint: fresh-root transfer
- PROVED: a one-layer leaf inflation using a fresh root preserves
  sort-0/1 canonical substitutability of finite witnesses, even for
  mixed interior/exterior cuts; it preserves the forced-tree DAG lower
  bound. See proofs/leaf_inflation.md. Ambient onto two-state observers
  containing a binary terminal from the old onto minimal-signature
  exponential cases inherit their lower bounds even when no ambient leaf
  has the required value.
- Gate 2 is not closed: full cyclic monadic upper bound remains open,
  as does a uniformly synchronized coding for arbitrary branching
  operations. The new proof is a scope enlargement, not a classification.

## Step 4 / Step 5 checkpoint: synchronized run codes
- PROVED: fixed-signature lower bounds for three distinct unary glyphs
  with powers inducing e,e,z; this includes every noncyclic non-LG
  two-state unary-only case. PROVED: two unary permutation glyphs plus
  a constant branching reset also suffice under the stated anchor
  condition. Full proofs: proofs/two_state.md. Both bounds survive
  ordinary subtree-DAG sharing. The constant-branch construction uses
  a long final run which forces singleton plugs at the mixed spine/tag cut.
- PROVED: efficient detection of the pair-graph condition in explicit
  operation tables without building trees (proofs/cyclic_algorithm.md).
- Gate 2 remains open: the lower-side slices do not exhaust arbitrary
  branching signatures, and the cyclic monadic upper is unresolved.
- Gate 3: arbitrary state count is covered for the cyclic rank-zero
  upper and native disjoint-run-code lower, but neither closes H at
  rank one. Do not replace the live manuscript.
- PROVED: a genuinely native additional binary-projection lower
  bound when both state values have leaf names. See proofs/projection.md.

## Step 2 final finite checkpoint
- CHECKED-FINITE: on all 4,582 noncyclic three-state orbits in the
  required binary/leaf signature, 3,460 pass the limited transport
  scan and 1,122 fail. CSV, log, command and SHA-pinned code are on
  this branch. The all-level hypotheses remain open.

## Step 7
- Drafted the English outline from proved statements only
  (SKELETON.tex), compiled locally to two pages without warnings.
  Scope and unresolved monadic implications are explicit; the live
  English and Japanese manuscripts stay untouched.
- PROVED (additional slice): a symmetric binary operation, including
  conjunction/disjunction, admits a native lower bound with a separate
  anchor leaf family (or a distinct depth-one anchor terminal) and the
  stated phase-tag hypotheses. Free orientation at the closing phases
  is refuted by a level-two mixed-plug example; the construction fixes
  opposite orientations at the two maximal closing tags.

## Closeout
- CHECKED-FINITE: `python3 -I census/verify_native.py` corroborates the native
  projection at levels 1 and 2, and separate-anchor AND at level 1, both
  languages, sorts 0 and 1.
- PROVED: raw typed thickness can already be exponential for a cyclic
  unary observer, while the particular raw construction fails sort-zero
  substitutability (`proofs/monadic_obstruction.md`).
- No submission, arXiv action, external contact, or purchase.
- CONJECTURE (late proof draft, not part of the proved inventory):
  `proofs/xor_draft.md` preserves a unary-reset construction for XOR/XNOR.
  Audit its shared spine/tag applications before promoting it. Gate 3
  decision and the live manuscript are unchanged.
