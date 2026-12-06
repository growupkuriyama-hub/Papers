# Progress

R5H-SYNCHRONIZED. Thirty-page English source and PDF add the exact length-two reset-role projection, bounding the graph by 4^|Sigma| states, and a polynomially recognizable marker-free sufficient condition under which the marked width-one 11/6 result extends. The width>=2 binary-weight approximation theorem and all earlier exact complexity and matched-access claims are unchanged. There is no unrestricted marker-free approximation theorem.

Local build clean (latexmk, no warnings); rendered pp. 10–11. TeX blob 7ca2dcd95750fafa7699967b4d25aeaebf744148, PDF blob 9ca4af71c565e879ef25f0065e7a6792c198790d, SHA-256 213cac9073b395f8d70bf1694e9fe707e67b72a65afd1baeedc482e0fb4ee83d. Prior 29-page manuscript commit cd189928a9917f2a81a91b4f36a48e7df029b558. Human author sign-off and independent review remain pending; not submitted.

Proof and tests: proofs/R5H-pool-search.md, proofs/R5G-local-reset-certificate.md, experiments/r5h-reset-role-check.log, experiments/r5h-safe.log, experiments/r5h-arbitrary-pool-check.log. Ordinary lex-order counterexample: L={aa,ab,ad,bc,bd,be,cd,ce,da,de,ea,eb,ee}, Pq={ad,bc,bd,be,ee}, H(Pq)=L minus da, but lex order also misses ea. This refutes the ordering heuristic, not existence of a suitable order. The exact role projection matched all 285 direct simulator instances; exhaustive four-letter and 500k seeded draws each at five and six letters gave no maximal-output counterexample.

Next operation: use fixed-alphabet-stage width-one coverage sets S_e and search or prove whether their mutual absorption can block every initial ordering for maximal q-omitting pools. If not, derive an order. Independently keep unit-weight second-level hardness and fixed-alphabet verification hardness in the queue. Do not assert those limits are closed.

New fixed-prefix counterexample (literal grammar verified): after a concrete full-alphabet prefix two rejected arrivals absorb each other, and either order fails to reach the combined saturated output. This rules out a prefix-preserving exchange argument, not the empty-start conjecture. See proofs/R5H-mutual-absorption.md.
