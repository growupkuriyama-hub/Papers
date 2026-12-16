# 301 — Fixed-cap characteristic samples with the original rank cap

For every admitted target of rank at most c, c at least one, the
materialized singleton-block grammar remains admitted: exact language,
goodness, fan-out, all-labels and shortest rule-witness thickness.
Its rank is still at most c, not a larger cap depending on the source
rule width. Every native row has only singleton terminal blocks.

Independently normalize local names and context pieces; the native
ordinary witnesses (including root names and the optional empty word)
then belong to the exact domain of products of at most 2fc+2f+1 factors.
Enlargement recovers those witnesses when their normalized sentences
have appeared. The actual capped learner has a characteristic sample in
its regular normal range, of linear cardinality in the original counted
presentation size and polynomial cost in that size and thickness.
The proof uses the newly verified exact language equality and weighted
compiled size, not the older sparse conversion with an increased rank cap.

Lean 4.19 warning-as-error and four named axiom checks passed with no
sorryAx. This closes the semantic/sample part of the fixed-cap
corollary. A single end-to-end metered proof of the revised enlarged-data
algorithm and the final whole-revision audit still remain.
