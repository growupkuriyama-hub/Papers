# Semantic upgrade of the short-word separation

Status: mathematical proof draft; no claim of priority. This strengthens the syntactic argument, still for unchanged KY2017 Algorithm 1. In particular, it does not rely on counting dead rules or unreachable labels.

Take the language in [the two-sided construction](P1-P2-two-sides.md), with n≥2. Extend its fixed alphabet by fresh e,g,w, and extend the language by

    {e} ∪ {g b h y : b∈{2,3}, y∈{2,3}^{n−1}}
        ∪ ⋃_{i=0}^{n−1} w h^i $ {2,3}^i.

Here h was already a fresh tag letter outside {2,3}. Write L'_n for the result. This adds linear nonterminals C_i for {2,3}^i and E for {ε}, with C_0→ε, C_i→2 C_(i−1) | 3 C_(i−1), E→ε. Add start rules S→eE, S→g2h C_(n−1), S→g3h C_(n−1), S→w h^i $ C_i. Each C_i has principal strong context (w h^i $,ε) and E has (e,ε). The earlier principal quotients remain exact because the new start letters differ. All previous size bounds hold: maximum target length ≤3n+3, total explicit context/grammar size O(n²), r=k=1, no typing.

**Obstruction.** Present a preamble containing e, every a x # z, every g b h y above, and any selected exposure seed or proposed evidence S, taking d out of the union; then present d. As before this single d forces a reset. Any pairs from this prefix stay available at all future stages: between resets the pools are frozen, and at a later reset the new pools contain their earlier members.

For each x∈{0,1}^n write b y=bar(x^R) where |b|=1. Context c_x=(a x #,ε) occurs in the preamble and still has quotient {z,by}; f=(e,ε) occurs and has quotient {ε}. Because g b h y has b and y as ordered nonoverlapping blocks, the candidate rule

    {c_x} → b {f} y

is in the pool. It is **globally valid**: b {ε} y={by}⊆{z,by}. Also {f}→ε is in the pool (empty terminal block) and globally valid. Thus the learner derives by from {c_x} at every stage from this reset onward. It selects {c_x} as initial exactly when by has not yet appeared as a substring of the observed positives, since z∈L'_n and by∉L'_n. Consequently every missing such test witnesses a genuine false positive. Additional rules and resets cannot undo the obstruction while the test string is absent.

Every positive word has at most one all-barred interval of length n. For the newly added g branch its two barred blocks have lengths 1 and n−1 with h between them, so this branch has none. The new w tags only carry a block of length ≤n−1; e has none. The original a x # z and d have none. Only the original aA_n and t_n A_n can carry such an interval, exactly one. Hence after this reset there is at least one false positive until all 2^n tests have appeared. Each requires a distinct datum from aA_n or t_n A_n.

With no seed added, any proposed S of cardinality <2^n gives a text that has already presented S by a stage where the recognized language is still incorrect. Thus no such S is a witness of *permanent semantic correctness on every text* at its first complete exposure. With a seed included, the reset exposes an exact sound subgrammar, so every later hypothesis includes the target; no more resets occur. This gives ≥2^n−|S|−|S_0| additional distinct positive examples before correctness, not merely an exponential-length historical prefix. Separately, the favorable-order upper theorem gives a polynomial prefix after which both grammar and language are stable. Neither side uses an exponentially long string, and no lower bound is claimed against a protocol with arbitrary direct access to future positive examples or against all other learners. MQ answers of Algorithm 1 do not add their queried words to E; this is exactly why derivability of by from a nonterminal is not enough to remove its initial label.

## Next adversarial checks
Check actual pseudocode conventions at ε, test n≤6 for exposure/coverage, and compare with the Clark–Yoshinaka dual algorithm and lecture notes. Consider a stronger order-independent theorem under finite factor congruence index. Do not treat semantic result as a P3 comparison of two different learners.
