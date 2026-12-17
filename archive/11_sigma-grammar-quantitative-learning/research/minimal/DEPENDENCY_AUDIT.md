# Dependency audit: self-contained manuscript

All proofs below are in `main.tex`. No proof uses a theorem from an unpublished Kuriyama manuscript. Citations to Paper 10 (cancellation provenance), Paper 01 (the bracketed doubling idea) and Paper 02-v3 (its three-letter variant) are historical only. Deleting those citations would not remove any inference, but their attribution is retained.

| Result (preserved label) | Proof location | Mathematical prerequisites |
|---|---|---|
| Shortening (`thm:shorten`) | §2 | Additivity, positive-size bases with arbitrary realized alternatives, typed homomorphism, lexicographically least derivation, counting cut edges. |
| Distributional congruence (`lem:distcong`) | §3.1 | One-argument composition with a generated filler; equality of distributions. |
| Soundness and monotonicity (`prop:sound`) | §3.1 | Definition of typed substitutability, distribution lemma, effective finite enumerations. Yoshinaka 2015 is credited for the construction, not used as an unproved step. |
| Characteristic samples (`thm:charsample`) | §3.2 | All of §3.1, reachable typed rule graph, size of a reaching context. |
| Canonical lift minimality (`prop:lift-minimal`) | §4.1 | Surjectivity and unary plug-in test for each row. |
| Pair graph (`prop:pair-graph`) | §4.2 | Definition of a local group, elementary transformation ranks and finite permutation monoids, reachability/SCC. The proof no longer invokes the structure theorem for minimal ideals or Rees matrices. |
| Simultaneous cancellation (`lem:lift-path`) | §4.2 | Rank consequence of the graph criterion, restrictions to windows and prefix collision in a finite product group. |
| Lift dichotomy (`thm:dichotomy`) | §4.2 | The preceding lift/graph/window results, linear non-deletion, depth/antichain counting and §2. |
| Same-observer separation (`thm:comb-evidence`) | §5 | §3.2 and finite enumerability from §4.1, a fully defined reversible stack parser, typed filtering, direct omission/locking argument. |
| Compressed evidence (`prop:compressed-evidence`) | §6 | Representative coverage in §3.2, acyclic minimum-rule-count derivations. Published straight-line literature is cited for terminology, not needed in the proof. |
| Explicit-output obstruction (`cor:explicit-output`) | §6 | §5 mandatory tree and unique type, §6 SLP upper bound, reconstruction soundness and direct RTG pumping. |

The external mathematical dependencies are elementary finite semigroup and graph facts, proved or specified in the text where used; no unpublished theorem is imported. The deleted unary isolated-letter comparison remains in the archive with its Paper 02-v3 dependency named.
