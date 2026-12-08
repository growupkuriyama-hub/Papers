# Checkpoint 55: Proposition 4.3 from ordinary trees to exact grammar

Proposition 4.3 is complete end to end. The exact postorder layout was proved both ways: every emitted row agrees with its original tree position, and every stored parent patch comes from the exact numbered child slot. `updateTime_exact` combines total compilation, exact decoded starts and productions, the rule count, and the total word-RAM bound for a fixed coded signature and observer table. It uses the deterministic bit trie, not the manuscript proof’s literal balanced search tree, and is not a claim about native Lean runtime. Coverage is 31/31. Full build, four smoke scripts (nested, repeated and empty samples plus a deep repeated comb), and a 488-declaration axiom audit passed. Manuscripts and PDFs unchanged.

## Earlier checkpoints (historical)

# Checkpoint 54: total tree compiler and indexed materialization

Every input forest (including empty and repeated samples) now successfully compiles to the indexed learner. Fresh-address intervals prove one parent patch per child; array patching stores exactly the raw links and preserves raw symbols and child lists. Linear compiler work is bounded in the same word-RAM model; a root-row theorem identifies immediate child addresses via prefix sums. In the reference position space, each child has the exact subtree and immediate context frame. The residual proof is pointwise identification of the executable emitted rows and links with that reference for every forest position, followed by the already established grammar theorem. Coverage remains 30/31; 463 audited declarations. Manuscripts and PDFs unchanged.

# Checkpoint 53: raw-tree occurrence emission and context certificate

An executable traversal emits reverse node rows and parent-slot patches from arbitrary ranked samples. Lean verifies the exact node count and the parent-patch count n−|D|, increasing child-to-parent indices, and an O(n) emission meter. The reference postorder position space has exactly n slots and maps onto occurrence rows, including for repeated trees. A separate bridge derives the exact context-key certificate from typed parents and computed subtree IDs. The checked tree-to-learner executable passed tests on nested branching, repeated roots and empty input; duplicate parent patches are rejected. Still open: prove the checked compiler never rejects genuine emitted input and matches the reference semantics at every index; cost the final array materialization as well. Coverage remains 30/31; 444 audited declarations.

# Checkpoint 52: emitted grammar and shared register execution

The executable fixed-register variant now uses the same arrays as the semantic proof. Its metered work has the same fixed-signature word-RAM bound. For certified occurrences, the actual emitted starts and rules are exactly the reconstruction grammar after decoding class identifiers; decoding is injective on emitted classes. No change to the manuscripts. Still open: derive and cost certified flat occurrences from arbitrary input trees, including context-key metadata. Coverage remains 30/31; 427 audited declarations.

# Checkpoint 51: executable learner budget and conditional semantic refinement

The actual flat-input learner runs its three passes with word-key interning, representative-array edges and weighted union, and constructs one rule per occurrence. The executable budget `runFlatLearner_standard_work` is within a fixed signature factor of `(r+1)n log(n+2)`. Replay proves each fixed-register key is the final key whenever dependencies are earlier in the visit order. Subtree identifiers respect original terms, context identifiers respect parent decomposition, observer values are exact, and the fixed-register composition returns the manuscript's Gram-mar classes for a certified occurrence representation. Empty input and two same-context subtrees with equal versus unequal observer values pass executable smoke tests. Remaining: derive the semantic metadata from arbitrary original sample trees and connect the executable output/rule stream to the fixed-register proof model without preconditions. Coverage remains 30/31, with 412 audited declarations. Manuscript and PDF unchanged.

# Checkpoint 49: two-value algorithm and end-to-end indexed work bound

Proposition 5.9 is verified in the explicit fixed-table word-RAM cost model: executable mixed-radix layout; indexed ground preprocessing; exact number of move-template checks; exact candidate list and finite array orbit decisions; polynomial metered work for all candidates, including initialization, copied flags and attempted writes. The meter covers the full scan, so early exit is safe. AND/XOR executable tests pass. For 4.3, the valid weighted forest maintains exact component sizes and the full indexed edge run computes precisely the learner's state classes; logarithmic root reads and per-edge costs are verified. The remaining formal work is balanced ordered key dictionaries and their end-to-end cost. Coverage 30/31 in the stated models; 381 audited declarations. No manuscript or PDF changes.

# Checkpoint 48: indexed observer implementation and logarithmic union queries

The two-value search now compiles to an exact finite-vector implementation with mixed-radix tuple addresses, ground-vector saturation, and snapshot/scatter orbit passes. The verifier proves matching recognition, exact orbit memory charges, and a conservative polynomial budget including template enumeration. AND/XOR run through the actual indexed implementation. For 4.3, size-doubling links and their logarithmic-depth root lookup are verified. An end-to-end work meter and the balanced-dictionary refinement are separate. Coverage 29/31, 364 audited declarations.

# Checkpoint 47: the cost statements are narrowed to concrete implementation gaps

For 4.3, verified exact equality of bottom-up subtree keys and top-down context keys, and that a one-edge-per-occurrence bucket-star plan gives exactly the learner's equivalence classes. For 5.9, verified the full finite candidate space, generator and candidate counts, the metered tuple orbit scans, and the polynomial bound for their combined indexed-model work. Positive AND and negative XOR batch tests pass. Concrete dictionary/union-find and indexed memory-management costs remain outside Lean; do not count either cost proposition as fully formalized. Coverage 29/31 and 347 audited declarations.

# Checkpoint 46: ordinary term-condition solvability implies the sequential bound

For arbitrary ranked signatures, ordinary polynomials allow repeated variables. The diagonal commutator is constructed as the meet of centralizing congruences; its derived series is equivalent to a descending central series terminating at equality. Factoring that series at its last nonzero layer gives a sequential quotient tower, preserving the length and giving the advertised recurrence and property P through the existing bounds. Positive projection and negative conjunction proof checks pass. Corollary 3.15 is complete, bringing coverage to 29/31 and 335 audited declarations. Manuscripts and PDFs unchanged.

# Checkpoint 45: observation rows and exact learner rule bound

For 4.3, a list model enumerates precisely the context/subtree occurrence pairs, with one row per input node, and bucket equality is exactly the generating relation of the reconstruction grammar. A surjection from the occurrence rows onto its rules proves the advertised rule count at most n_S. This list model is not a fast interning implementation and does not claim a runtime bound. Coverage 28/31; 326 audited declarations.

# Checkpoint 44: cancellation number computable, including infinity

Proposition 5.8 is now complete. The uniform cutoff uses attained maximum hole counts for each good summary, exact replacement of all children at a fork, and finite rank compression; under boundedness, every sensitive context has at most max(1,r)^(q*2^q) holes. The executable search returns none exactly when no bound exists, or the least positive bound otherwise, agreeing with `cancellationNumber`. Unary-cycle smoke test returns 2. Coverage 28/31 and 319 audited declarations. No manuscript or PDF changes.

# Checkpoint 43: executable decision for every cancellation threshold

For arbitrary finite ranked signatures and every input threshold k, a finite fixed point on (base, nonempty-switch outputs, capped hole count) is proved equivalent to existence of a realizing context. This gives an executable and checked decision for CancellationBound a k. Threshold 2 fails for AND and holds for XOR in the smoke tests. The remaining step of 5.8(2) is the uniform finite-versus-infinite cutoff, with an attained-maxima proof recorded in CANCELLATION_CUTOFF.md for formalization. Coverage 27/31 strictly kernel-audited manuscript results, 310 audited declarations. No manuscript or PDF changes.

# Checkpoint 42: general finite decision and exact switch summaries

Proposition 5.8(1) is checked: arbitrary finite supports and acceptance sets, both absolute (on exactly the ground values) and relative, and the rooted restriction. The decision procedure enumerates executable finite witnesses and agrees with the manuscript predicate. AND/XOR smoke tests pass. For 5.8(2), non-leaf endpoint values are computed exactly, and the pair of base and nonempty-switched outputs is verified at every fork in an arbitrary ranked signature. Coverage 27/31 strictly kernel-audited manuscript results, 306 audited declarations.

# Checkpoint 41: exact decision for two-value conjunctions

The pair and four-result orbits are now composed at the split node for arbitrary finite ranked signatures. The executable test is proved equivalent to the existence of a relative conjunctive context on two distinct ground values. It accepts Boolean AND and rejects XOR. `TWO_VALUE_COST.md` records a separate polynomial RAM work analysis, not formalized as a machine model. Coverage 27/31 strictly kernel-audited manuscript entries; 297 audited declarations.

# Checkpoint 40: finite cost-rank and context search

Proposition 5.8(3) is executable after compressing rank values to at most the carrier size, preserving order and equality without assuming ranks are injective. Smoke tests accept left projection and reject Boolean conjunction. For 5.8(1) and 5.9 the executable ground-value fixed point and exact synchronized context orbits are now verified. The orbit searches at most q^k distinct tuple states, which gives q² and q⁴ for the two relevant arities, without a claim yet about end-to-end running time. Proposition 5.8(2) remains open. Coverage 27/31, 294 audited declarations.

# Checkpoint 39: exact unary cyclic example

Proposition 3.8 now has a checked chain normal form, modular derivation/evaluation semantics, CRT witnesses for all state/type pairs and an explicit worst pair requiring at least m*q nodes. The proof covers m=1 and all q≥2 coprime to m. Hence ordinary thickness is m and both the realized-pair count and typed thickness are m*q. Total 27/31 and 282 declarations audited. No manuscript or PDF changes.

# Checkpoint 38: complete the three-element classification and upper bounds

The kernel checks that the four priority buckets are disjoint and cover all 1,077 polynomial rows (837 cap-3, 12 cost rankings, 12 layered-cancellation certificates, 216 two-element affine quotients). The quotient cases have congruence-cancellation bound exactly 2, with explicit failure of the bound 1. The bucket assignment does not assert that the sufficient predicates are mutually exclusive. The general ranking and layered recurrences, group-word extension lemma, and exact AND/XOR separation are independently verified. Together with checkpoint 37, this closes theorem 5.10 and raises coverage to 26/31. All 275 audited declarations use only the usual foundational axioms, or none. Neither manuscript nor PDF changed.

# Checkpoint 37: all 19,683 ternary tables have a checked verdict

All 1,077 positive rows have kernel-checked term-matrix closures and sequential quotient towers. Matrix soundness includes repeated variables, and the verified one-/two-layer ordinary term condition is equivalent to the polynomial classification. The 18,606 negative and 1,077 positive codes are disjoint and cover the entire interval by cardinality; that interval bijects with all ternary operation tables. Thus the main exponential-versus-polynomial, solvability, and learning-data dichotomies and both exact totals are verified. The theorem entry remains partial because the priority-selected upper bounds for the other 240 rows (12 rankings, 12 layered cases, 216 quotient cases) are not yet independently verified. 261 declarations are audited.

# Checkpoint 36: exact lower split and cancellation upper bucket

Table decoding is injective on the enumerated interval and surjective onto all labelled ternary operations. For each of the 24 proper-support rows a checked unary-map closure rules out every absolute context. The cap-3 closure certificates for all 837 designated cancellation rows pass, and imply polynomial typed thickness and characteristic samples. PR #213 passed and merged. The coverage count remains 21/31 while other upper categories and ordinary solvability are outstanding. 252 declarations audited.

# Checkpoint 35: complete lower witness corpus checked

The pinned JSONL lower corpus is converted to concrete translation programs and checked by kernel reduction in 77 disjoint, ordered batches. The verifier proves 18,606 distinct table codes, each with a genuine conjunctive context, and checks the metadata totals 18,582 full-support and 24 proper-support witnesses. Absence of full-support contexts on the latter 24 remains separate; the 1,077 upper tables are not yet verified here. Coverage remains 21/31. 241 declarations audited.

# Checkpoint 34: sound conjunctive-context certificate core

The lower-side validator constructs a genuine two-hole context from three translation programs and verifies relative conjunction by finite decision. Conversely every unary context of a binary named algebra has a translation program, so a verified closed set of maps covers all unary contexts. One explicit three-element conjunction example is checked. This is a checker result, not an exhaustive classification; PR #211 passed and was merged. Coverage remains 21/31. 236 declarations audited.

# Checkpoint 33: sound binary certificate core

A switch summary captures the exact outputs of nonempty subsets at each node. Seed and closure inequalities for capped counts imply a true cancellation bound for the actual arbitrary tree contexts, not just the coded skeleton. For named binary algebras the nonleaf range is exactly the image of the binary operation. An explicit finite certificate for addition modulo three passes kernel decision. No all-table claim: the 19,683-table export and other witness families still need to be wired to checkers. PR #210 passed and was merged. Coverage remains 21/31. 230 declarations audited.

# Checkpoint 32: finite semigroup classification complete

Theorem 5.12 is fully verified without assuming Rees representation: a nonempty finite semigroup has a minimal ideal, the corner at its idempotent consists of units, and explicit left/right normalizations construct the Rees coordinates with uniqueness. The five equivalent tests (polynomial typed thickness, sequential solvability, no relative conjunctive context, all idempotents in the ideal, local groups) and both polynomial characteristic-sample formulations are proved. The previously verified obstruction gives the exponential lower bounds on characteristic samples and locking sequences. PR #209 passed and was merged. Coverage: 21/31 full; the three-element certificate classification remains open. 224 declarations audited.

# Checkpoint 31: positive semigroup branch in Rees coordinates

The adjacent ideal stages, rectangular layer, and group-coordinate layer compose to a sequential tower of length |S|+2. The proof transports between actual iterated quotients and direct quotients. It yields explicit polynomial bounds in grammar size and ordinary thickness for typed representatives and total characteristic-sample size. PR #208 passed and was merged. Coverage remains 20/31 pending the minimal-ideal representation and complete equivalences. 217 declarations audited.

# Checkpoint 30: group coordinates in the minimal ideal

On each fixed box of the outer-coordinate congruence, a linear polynomial is constant or has fixed outer coordinates and a product of one-variable group reads in left-to-right order. Dummy reads retain the order of holes whose values are fixed. Cutting the product at the two specified positions and canceling on both sides proves sequential abelianness. PR #207 passed and was merged. Coverage is 20/31; the remaining chores for the positive semigroup direction are tower transport, finite ideal stages, and the representation theorem. 210 declarations audited.

# Checkpoint 29: rectangular-band collapse

For the concrete quotient by the outer-coordinate congruence, the minimal ideal becomes a rectangular band. On each fixed class box a linear polynomial is constant, or its two coordinates each read at most one input variable. This proves the linear abelian term condition, not just the weaker ordered condition. The pullback of the new congruence is the original ideal-collapse relation. PR #206 passed and was merged. Coverage remains 20/31; only the group-coordinate layer and assembling the ideal chain remain before the positive branch can be proved given Rees coordinates. 207 declarations audited.

# Checkpoint 28: adjacent ideal layers

An adjacent ideal layer is linearly abelian, hence sequentially abelian: after collapsing the lower ideal, every binary operation with an input from the distinguished class is constant, and each linear polynomial on the product of the specified classes is constant or a projection. The construction uses the actual quotient and proves that its pullback is exactly the upper ideal congruence. Coverage stays 20/31; the main semigroup theorem remains partial. 203 declarations audited.

# Checkpoint 27: semigroup corners and actual Rees congruences

Given Rees coordinates for K, every idempotent e in K has a group isomorphism onto the actual corner eSe, with explicit multiplicative and identity preservation. If e is outside K then eSe contains two distinct idempotents, so it is not isomorphic to a group. Thus (4)↔(5) of Theorem 5.12 is proved under the coordinate hypothesis. The ideal-collapse congruence and the same-outer-coordinate congruence have been constructed for the named semigroup observer, and the latter refines the former. Still open: construct coordinates for a finite minimal ideal (or explicitly import the representation theorem) and prove sequentiality for each factor of the chain. Coverage stays 20/31 full, with 200 audited declarations. Checkpoint 26 passed Actions run 47631370753 and merged in PR #204.

# Checkpoint 26: the finite-semigroup lower branch and Rees translations

With each semigroup element named, an idempotent outside any nonempty two-sided ideal gives an actual relative conjunctive context and hence the exponential typed-representative, characteristic-sample, and locking-sequence bounds. The idempotent-power lemma is proved from finiteness. Conversely, the long-product step is checked: if all idempotents lie in the ideal, every product of length at least |S|+1 lies in it. Lemma 5.11 is verified under the Rees-coordinate hypothesis used by the manuscript, for translations by arbitrary ambient elements. Theorem 5.12 remains partial: the Rees structure theorem, local-group corner identification, and the sequential term conditions for the ideal layers are not inferred from these lemmas. Counts: 20/31 full and 194 axiom-audited declarations. Example 3.19 passed Actions run 47631128485 and merged in PR #203. The latest English and Japanese source already restricts the learning lower bound to characteristic samples and locking sequences; no manuscript or PDF changes were made.

# Checkpoint 25: independence examples for congruence layers

Example 3.19 is verified. The four-element quasigroup table has only equality and total congruences, each choice of the first variable has an explicit obstruction to the sequential term condition, and the total congruence is cancellative with cancellation bound 5. The proof excludes all sequential quotient towers: an embedding of the quasigroup would survive each sequential quotient, so it cannot end in a singleton. Conversely, the two-element null semigroup is linearly abelian but all its cancellative congruences are trivial. Example coverage is separate from the 19/31 theorem count. Theorem 3.17 and Corollary 3.18 passed Actions run 47630897763 and merged in PR #202. Next: the group-word extension lemma or the finite semigroup classification.

# Checkpoint 24: cancellative and mixed layers

Theorem 3.17 is verified. In a fully sensitive switch context the independent child switch value sets combine exactly. If a second child has a hole, a translation slice indexed by the first child omits the base root value, so the parent cardinal is strictly greater. Counting the resulting branching levels gives 1+r^(s-2) as the cancellation threshold, with the injective-translations special case. Corollary 3.18 is verified via a quotient tower with a uniform bound for both kinds of layer. This uses the exact quotient proof of 3.13 and does not use three-element certificates. Count: 19/31 full. Checkpoint 23 passed Actions run 47630620374 and merged in PR #201. Next: the four-element quasigroup counterexample and the group-word lemma, then the finite semigroup/three-element classification.

# Checkpoint 23: quotient and sequentially abelian bounds

Theorem 3.13 now uses the actual quotient algebra and its least representatives of the same class to shorten a frontier. Theorem 3.14 is verified: in a fully sensitive switch configuration, all prefix outputs lie in the same class and are pairwise distinct in the order provided by the sequential term condition. Constants in linear polynomials can be arbitrary algebra values. The linear abelian term condition implies the sequential one. For Corollary 3.15 the sequential tower recurrence, a closed polynomial bound, and the rank-zero case for grammars with a start state are verified; the bridge from the usual commutator-derived series into this tower is not formalized. Count 17/31 fully verified; 168 distinct audited declarations, including axiom-free ones. Checkpoint 22 passed Actions run 47630399398 and merged in PR #200. Next: cancellative layers (3.17), starting from independent child switch sets and strict growth at genuine forks.

# Checkpoint 22: constant-thickness Boolean theorem

Theorem 3.20 is now verified in full: a non-affine onto two-element observer admits a productive RTG with at most C(n+1) states and rules, ordinary thickness at most C independent of n, and typed thickness at least 2^n, including n=0. Compile only ground and rooted alternatives; every auxiliary template has a bounded-size witness by substituting the same cheap ground tree. Counts distinguish identical root templates owned by different states. This grammar need not satisfy the substitutability hypotheses; the distinct learning family in Corollary 5.7 retains the linear-thickness bound. Coverage: 15/31 full (31/55 weighted), 4/6 main results. Corollary 5.7 passed Actions run 47630194526 and merged in PR #199. Next: congruence and sequentially abelian layers.

# Checkpoint 21: Boolean learning dichotomy

The two polarities of the normalized rooted conjunction are now realized by actual tree contexts with ground siblings. The affine direction has the explicit cubic characteristic-sample upper bound; the nonaffine direction inherits linear ordinary thickness and the exponential lower bounds for characteristic samples and locking sequences. Corollary 5.7 is verified (14/31, weighted 26/55). Theorem 3.20 still requires the stronger constant-thickness witness. Next: compile the finite lists of alternatives for each level, use the same cheap ground tree at every level and every auxiliary template, and count rules even when a syntactic template is shared.

# Checkpoint 20: affine side and binary restriction for Boolean observers

Baseline remains `5c366398e93ac25307341dd1a99cc71b9bf3f903` (20 pages). Local `lake build` succeeds with Lean 4.19.0. 148 declarations have kernel and axiom audit output with only standard dependencies. The sharp finite-group proof 79ce2da passed [Actions run 10](https://github.com/growupkuriyama-hub/Papers/actions/runs/47625231929). Checkpoint 11 passed Actions run 11 and was merged in PR #192. The compiler checkpoint f4a71b8 passed Actions run 12. Theorem 5.5 passed CI run 15 and merged in PR #194; this corollary has a separate CI run.

- Lemma 2.2 is complete. Lemma 5.1 is complete via three declarations: the type-refinement product preserves regularity, the filter preserves typed substitutability, and a deleted-tree target must be ruled out by every qualifying sample/lock. The finite signature yields a countable term type and hence a text for every nonempty target. The witness assumption that the deleted tree was in L is explicit.
- Lemma 5.2 is verified using a unique bottom-up state and a unique induced hole role. Its conclusion also holds without a productivity assumption (stronger); regularity is not needed for this individual lemma.
- Lemmas 3.4 and 3.5 are now verified. The arbitrary-permutation word identity and noncommutative finite-group contiguous block are checked; the abelian Davenport threshold is defined as the least universal bound for nonempty subsequences with product one, proved finite and at most group order. Conjugation is now attached to the context-word argument.
- Theorem 5.5 is fully verified by `relative_conjunctive_exponential_lower`. It covers relative (including non-rooted) two-hole contexts over the realized carrier. The RTG is productive with a single initial state, has at most cn+c rules and ordinary thickness at most c(n+1), and forces a tree with at least 2^n expanded nodes both in qualifying characteristic samples and in syntactic locking sequences. This is not a bound on sample cardinality or run time.
- The one-hole context has exact expanded-node accounting. A context derivation can be factored from a successful derivation and plugged with any other tree of the same state. In a minimum typed representative, two nodes on a root-to-leaf path cannot repeat the same state and observer value: replacing the upper occurrence by the lower one is strictly smaller. The Lean result expresses the two locations as nested derivation contexts; the global path-length/cardinality and antichain bounds remain.
- Coverage: 13/31 full lemma/proposition/theorem/corollary entries, weighted 25/55 (six main results weighted 5 and other results 1). Three of six designated main results are proved in full (3.6, 4.4, and 5.5); the 3-element certificate totals are not Lean-verified. Neither a partial lemma nor a local theorem named in a plan counts as success.
- New: all branch labels in a typed-minimal derivation are distinct; each is a realized pair. There is a path whose length equals the node-height, including the nullary case. `P10.RTG.height_le_realizedPairs` proves the exact μ bound; no replacement by the coarser m·q estimate.
- The numerical big-node bounds and the exact arity-budget formula are verified. A cut with one hole per big-subtree frontier leaf now exists in an actual derivation, with no ancestor/descendant overlap by construction. Replacing any nonempty selected subset by strictly smaller terms in the same states preserves derivability and strictly decreases the exact expanded node count.
- Theorem 3.10 is proved with the exact bound, including the nullary case: finite κ_D implies τ ≤ T+(κ_D−1)μ(1+(r−1)T), with T=1+rθ. θ and τ are finite maxima of attained minima; μ is the actual count of realized pairs. `cancellationNumber_isGreatest` checks κ_D−1 is the maximum of the sensitive hole counts with 0 added. Hole labels are canonical disjoint indices; no weakening to one fixed choice of replacements.
- Lemma 3.3 is verified: flattening preserves algebra evaluation for arbitrary child words, reversing factors under antihomomorphisms. When each operation uses each argument once, each indexed hole of the composed context occurs exactly once. The flattened list intersperses constants and unary transforms; consecutive constants multiply and a missing constant corresponds to the identity.
- Theorem 3.6 is verified at the sharp threshold θ, not at the weaker 1+rθ. The noncommutative case uses |G|, the abelian case uses D(G); `linear_group_two_inequalities` also verifies the chain through the coarser bound in m and q. Equal numerical increments are handled by retaining their distinct hole labels; no values-based deduplication is used. The nullary case is explicit.
- Generic macro compilation is verified: finite auxiliary template states give ordinary RTG rules without unit productions; language soundness/completeness, and transfer of determinism and reset freedom from syntactic separation, are proved. This is infrastructure, not a proof of the rare-family separation or size bounds.
- For a tall seed, the precise auxiliary-state selection is now verified. No root is a proper subtemplate of a root, proved using variable multiplicity, hole depth and a finite size budget for the seed collision. This gives a deterministic reset-free RTG with exactly the rare-family language and a unique initial state. In particular the rare-family language is substitutable.
- Corollary 5.6 is verified: two distinct realized elements in a semilattice yield a comparable pair and a relative conjunctive context, then the exact exponential evidence theorem follows.
- Theorem 4.2 is proved for the actual set-driven positive learner: supported subtrees, same-type common-context edges, their equivalence closure, and the quotient RTG. Distribution equality survives every derivation. Enlargement gives a grammar map. A finite positive set gives a finite reconstruction state space and regular output.
- Theorem 4.4 is proved for the actual quotient learner. The typed trim preserves language and gives productive reaching contexts; shortest marked contexts have at most N−1 edges. The explicit union of state and rule witnesses is characteristic, with at most N+P′ distinct trees and the exact total expanded-node bound (N+P′)N(1+rτ), including the zero-arity and empty-trim cases. The comparison with (mq+Pq^r)mq(1+rτ) is checked by injections.
- Theorem 4.4 passed branch CI and was merged into `main` by PR #196. Corollary 4.5 is now verified with the manuscript's explicit μ-bound and an explicit uniform coefficient in the cubic grammar-size bound, including s=0. The behavioral and conservative TxtEx claims in Remark 4.6 are checked; the conservative hypothesis representation retains an unchanged finite sample when no update is needed.
- Corollary 4.5 and the conservative learner passed CI and were merged in PR #197. For the Boolean dichotomy, the affine typed-thickness inequality is proved, all 16 binary truth tables are verified by the kernel, and a general nonaffine observer operation is proved to have a binary nonaffine AND-with-polarities restriction. This is not yet a proof of the Boolean dichotomy: derive tree contexts from the restriction using surjectivity, then prove the strong constant-thickness representative lower bound and the learning-side equivalence.
- Next: construct and connect those contexts, then audit all three-element and semigroup classifications. Keep the article free of Lean disclosures; alter it only for mathematical corrections.




