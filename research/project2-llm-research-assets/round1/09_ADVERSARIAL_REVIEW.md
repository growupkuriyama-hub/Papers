# 09 — Adversarial review (self-review in the same session; NOT independent review)

## On Theorem A.1 (LReach ⊆ Env ⊆ Cover_1)
- *Quantifiers.* Holds for every K ⊆ X_{k,r} because it rests on 06 `thm:hierarchical-envelope`, which this run did not re-prove. If that theorem has a gap, A.1 inherits it. The step-(i) argument also needs Chang's equivalence to be applicable in *any* context; on positive data the Consistency clause is vacuous, so this is fine, but on FUNC data with outputs it is not automatic — A.1 is a positive-data statement only.
- *Triviality risk.* The inclusion is close to "a restricted closure is contained in the unrestricted closure of the same witnesses". The non-trivial content is the strictness pattern (A.2c) and the identification of *why* it is strict (A.3: overlap chains), not A.1 itself. Score accordingly.

## On Prop A.2 (Chang predicts no order effect)
- Chang's coverage was defined for FUNC tasks with outputs; the positive transport (f ≡ 1) is ours. A reader could object that Chang never intended coverage for positive-only LMs. Agreed: the comparison is between closure operators, and the neural POS test is an inductive-bias test that neither theory strictly addresses.

## On Prop A.5 (bigram co-prediction)
- This is the strongest objection to route A and it came from our own computation. The D4 symmetry of 06's order effect is exactly the symmetry of cyclic adjacency; the bigram support reproduces K13's reach and contains K10's obstruction. Any "06 order effect" observed in a network is therefore not evidence for laminarity unless bigram is controlled. The prereg did this; the within-shape exploratory analyses show the order effect does not survive in the global Transformer's A-half.

## On the POS experiment
- *Prediction selection.* Primary test fixed before runs; exploratory analyses are labelled and were chosen after seeing the primary result (the A-half and pairmiss analyses were motivated by the S4 sanity failure and by the brief's list of competitors). They could be a garden of forking paths; their role here is to *weaken* the primary claim, not to strengthen it.
- *What does the significant β_reach measure?* In the pooled design reach06 varies mostly *between shapes* (rows 9/12 vs 10/13). A shape-level property correlated with 06 unreachability but not with bigram/pairmiss/Hamming (e.g., higher-order tuple coverage, affine geometry of K) could explain it. Not ruled out. A triple-coverage control was not run.
- *Seed dependence.* 5 seeds × 4 rows = 20 clusters; CIs are cluster-bootstrap percentile intervals; orders within a cluster are treated as dependent. Adequate for an initial M4 check, not for strong claims.
- *Shortcut.* GRU/window models fail the copy sanity check, so their larger effects are not about the target language. Only tf is interpretable, and it is the one with the weakest order effect.
- *Leakage.* None possible (test = complement of 5 training words); verified by assertion.
- *Scale.* 5 training strings is an extreme inductive-bias probe. Prop P0: an MLE learner gives no mass to unseen words at all; everything measured is bias of an under-trained model. Generalization to realistic training regimes is unknown.

## On the FUNC pilot
- Decision not to run confirmatory FUNC was taken after seeing the pilot. Disclosed. The pilot cannot say anything about P vs L.

## Absorption by prior work
- Chang: our refinement (laminar vs path) is not in their analysis as far as the retrieved text shows (Sec. F fixes I={1,2}, path length unanalyzed). `[UNVERIFIED NOVELTY]` — the full appendix beyond the retrieved span, and follow-up works, were not checked.
- Pruthi: D_pair is an adjacent-pair statistic and would co-predict the order effect like our bigram control. Their benchmark was not run.
- Kuhlmann block-degree (archived A.4): the ordered-scheduling layer of 06 is block-degree; we did not use it here.

## Verdict of the review
The defensible claims are: (1) A.1–A.3 as exact statements on positive data; (2) A.5 as a counterexample to 06's distinctiveness for the order effect; (3) a pre-registered positive H_A in a 5-string POS probe, which exploratory analysis attributes to between-shape differences rather than to slot-order laminarity in the global Transformer. Any wording stronger than this would be overclaiming.
