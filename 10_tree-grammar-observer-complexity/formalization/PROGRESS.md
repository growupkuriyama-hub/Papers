# Checkpoint 1: foundations and independent evidence lemmas

- Baseline: `5c366398e93ac25307341dd1a99cc71b9bf3f903`. Pinned Lean 4.19.0, Mathlib v4.19.0 plus locked transitive revisions; `lake build` succeeds locally.
- All 13 audited declarations passed the local kernel and use only Lean's standard logical axioms listed in AXIOM_AUDIT.md. The exact distribution congruence lemma (2.2) is proved. Lemma 5.1 is partial: the type-substitutability, characteristic-sample, and locking implications are checked; the last takes explicit existence of a text for the nonempty deleted target. Regularity and the ground-term countability bridge remain to be connected.
- Minimum ordinary/typed representatives exist for productive/realized pairs; max thickness, positions, and pumping are not yet formalized.
- CI workflow separate next checkpoint; not yet a verified run. No mathematical counterexample has been demonstrated.
- Essential mathematical coverage: 1 of 31 lemma/proposition/theorem/corollary entries; 0 of 6 core results (thm:A, thm:abelian, thm:charsample, thm:conj, prop:three, thm:semigroups). To keep the weighted measure honest, give these six weight 5, other result entries weight 1, and count only full local verification: weighted local coverage 1/55; do not count partial Lemma 5.1.
- Next: complete the filter product construction (nonempty regular target), formalize the rooted-normalization calculation, then connect reusable RTG replacement machinery. Work does not touch main or other papers.
