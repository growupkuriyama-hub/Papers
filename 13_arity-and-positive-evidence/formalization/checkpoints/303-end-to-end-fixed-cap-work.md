# 303 — End-to-end measured fixed-cap update and query

The measured runner uses the actual collector's fixed regular-shape
recognizer and bounded-expression enumeration, the exact capped
product enumeration, the actual measured normalizer, explicit
character-by-character comparisons against input data, and the native
ordinary compiler/query runner. Its output agrees with the semantic
fixed-cap enlarged-data code. Both the cost of enlargement and the
mass of the resulting data list are bounded; duplicates are charged
before the ordinary runner collapses them semantically.

The explicit fixedBudget expression composes the existing fixed-shape
recognizer, bounded inventory and fixed-rank ordinary work budgets
with the new enumeration/preimage debit. At fixed alphabet, typing,
fan-out, cap and cut allowance it is polynomial in input data mass and
query length in the same list-cell operation model. This is not a
wall-clock benchmark. The use of data mass instead of maximum input
length preserves the exact preimage because normalization preserves
length; its additional candidates are covered by the metered bound.

Lean 4.19 warning-as-error and six named axiom checks passed with no
sorryAx. The unified fixed-cap statement and final current-source
coverage/build audit are tracked separately.
