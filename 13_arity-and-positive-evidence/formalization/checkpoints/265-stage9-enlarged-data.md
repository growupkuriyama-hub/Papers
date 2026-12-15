# Checkpoint 265: Stage 9 Enlarged data

Target: `lem:enlarge` in both `learning.tex` files of the
`88ce714` manuscript. This is the new general transfer lemma,
not the subsequent polynomial-time fixed-cap application.

`P13.EnlargedData.enlarge` is an executable finite-set presentation:
enumerate words over the supplied complete finite alphabet at lengths
seen in the data, filter by the decidable domain and reverse-image test,
include the original data and remove duplicates. `mem_enlarge` proves
the exact membership specification. `enlarge_nodup` and `enlarge_ext`
show the output represents a finite set independent of input order and
multiplicity at the level of membership. The statement works for an
arbitrary hypothesis type and sound operator.

`enlarged_data` proves preservation of soundness, transfer of a
characteristic sample by the finite-set image, and nonincrease in
total length-plus-one cost. No idempotence or compositional law is
assumed. The target-language membership hypothesis is required in both
directions, uniformly over the original target class.

Standalone Lean 4.19.0 passed with warnings as errors for the module
and its imported smoke tests. A three-cycle tests genuine inverse
images rather than direct images; a second fixture tests strict cost
reduction when images collide. Four named axiom checks passed,
with only `propext` and `Quot.sound` where needed and no `sorryAx`.

Still to verify: the finite-semigroup direction of Theorem 2.9
(checkpoint 264), the square-graph decision and time bound, the
particular bounded domain and rank cap in the reduced-sample corollary,
the revised Boolean-emptiness argument, and full new-baseline coverage
and regression. This checkpoint assumes no claim about the running
time of unrestricted enumeration.
