# P1 candidate: one-post-seed-reset transfer for KY2017 Algorithm 1

**Status: complete draft proof, not yet adversarially checked or novelty-cleared.** Algorithm is unchanged, untyped, on a nonempty L⊆Σ*. Positive texts enumerate L in any order with repetitions; the result bounds the size of *one* favorable positive prefix, not every order or an effective way for the learner to choose it.

## Definitions
For a finite nonempty seed S⊆L, form the untested candidate universe U(S) from J=Con(S) and H=Sub^{≤r+1}(S) exactly as in Algorithm 1. It consists of nonempty context-set labels of size ≤k, all rule candidates with those labels and H, and one initial-label candidate per label. For any pool U, let q(U) be the number of positive data sufficient to expose, as substrings, a witness tuple for each globally invalid rule and a witness string for each globally invalid initial label. Equivalently we may upper bound this using at most r positives per bad rule and one per bad initial label. Global validity uses the full quotient C^L of each context-set label; sample validity uses its intersection with Sub(D) on the RHS and in the initial test. Every context set is nonempty, so each string in C^L is a factor of a positive word; choose any context in C and plug in the string. This covers ε and empty component languages; an invalid terminal-only rule is rejected without supplying test factors.

S is an exposure seed if the full-valid part of U(S) contains a subgrammar generating L with the designated initial labels. Extra valid rules cannot spoil soundness. These conditions concern the actual algorithm's candidate universe, not a modified learner.

## Theorem, favorable-order bound
If all words of L have length ≤B and S is an exposure seed of cardinality s≥1, then Algorithm 1 has a positive enumeration whose grammar stabilizes by a prefix of at most

    s + Q(s,B) + 1 + Q(s + Q(s,B) + 1,B)

positive inputs, counting repetitions. Here one valid bound, for positive integers r,k, is

    a(m,B) = [m (B+1)(B+2)/2]^k,
    t_j(m,B) = m (B+1)^(2j),
    Q(m,B) = a(m,B) + Σ_{j=1}^{r+1} (j−1) t_j(m,B) a(m,B)^j.

Each such positive prefix can be extended by any continuation of positive inputs from L without changing subsequent grammar output (in particular it can be extended to a full text). With fixed r,k, the count and explicit positive-data volume are polynomial in s,B. No aggregate MQ claim for an infinite continuation.

## Proof
Present the words of S consecutively. Let D_t⊆S be the last-reset sample by the end of this prefix; if the reset at that endpoint occurs, skip the old-pool phase. Until the next reset the universe remains U(D_t), and each of its currently unrejected invalid candidates can be refuted by a finite list of at most Q(s,B) positive words in total. Indeed there are at most (B+1)(B+2)/2 hole intervals per datum (including empty intervals), at most (B+1)^(2j) placements for each j-tuple of ordered blocks per datum, and at most a(s,B) labels by sorted padding of nonempty sets. A rule for a j-tuple has j labels and j−1 RHS nonterminals, each requiring at most one positive lift. An invalid initial label needs one.

Feed that list, stopping at the *first* reset. If no reset occurs, its exhaustion gives a grammar made of all and only globally valid candidates of the old pool. It is therefore sound. If it already generates L, it is stable: later positive words cannot force a reset, and full-valid tests are invariant under further data. Otherwise append one word of L not in its language. This forces a reset, even if that word appeared earlier in the stream, because the coverage guard checks the full accumulated data. The reset sample T contains S and has cardinality at most s+Q(s,B)+1.

Once a reset sample T contains S, all candidates from S are included. In every subsequent hypothetical stage *without* a reset, the seed's exact subgrammar is still present: global validity implies validity on every finite test set, including the initial-label condition. Thus L is contained in every interim hypothesis and no next positive input can trigger a reset. The universe U(T) is fixed. Present positive lifts for every remaining globally invalid candidate, requiring at most Q(|T|,B) extra positive inputs by the same count. Now the grammar contains exactly the full-valid candidates, generates L by the seed, and remains unchanged on every positive continuation. The pre-reset and post-reset counts give the displayed bound. ∎

## Corollary: short-word no-go for the standard dual learner
If L has a CFG of polynomial size with a sound k-context presentation using at most r RHS nonterminals, and all target words have length ≤B, a seed can be chosen with ≤k|N|+|P| words for a reduced version of the grammar. Choose a yield from each nonterminal and plug it into each of its ≤k contexts. The sound pre-fixed point contains the yield, so the result is positive. For every retained rule choose a full successful derivation using it (reachability and productivity), and present its yield: its terminal blocks occur ordered without overlap in that word. Name each symbol by its presenting context set; if different symbols have the same name, all mapped rules are still globally valid and the mapped grammar contains the original language. Thus the full-valid seed candidates generate L. In the special case B=poly(n), presentation size=poly(n), r,k fixed, the minimum achievable number and total length of distinct positive data at syntactic stabilization are polynomial. This does not establish order-independent small characteristic samples or exclude a lower bound for large r,k, arbitrary ordering, or a different protocol.

## Audit targets
Compare with quantitative statements or implicit proof in the Yoshinaka 2011/2012 predecessor; compare with CEH2010 under its distinct CBFG conditions. Verify exact reset test against original pseudocode. Explore deterministic exhaustive finite tests separately. For unbounded L, the same two-pool lemma should use maximum lengths and number of the *chosen* lifts; no assertion that those lengths are bounded by presentation size. The possibility of short local tests with long shortest positive lifts is a distinct obstruction. Do not add to main.tex before this audit.
