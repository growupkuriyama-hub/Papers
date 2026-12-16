# 302 — Metered enumeration of capped products

The actual bounded-product enumerator now has an equivalent
list-cell-metered implementation. It reuses each previous level,
checks lengths after enumeration, and charges both copying the left
factors in individual concatenations and concatenating the result
lists. If b is the number of base words, l their maximum length and
k the cap in factors, the explicit debit is polynomial in b,l for
fixed k. It returns exactly the original short candidate list,
including its duplicates, before the preimage filter.

Lean 4.19 warning-as-error, an executable short-product regression,
and three named axiom checks passed with no sorryAx. This is the
product enumeration stage; the measured DFA basis, measured
normalizer/preimage scan, and measured downstream ordinary learner
must still be composed.
