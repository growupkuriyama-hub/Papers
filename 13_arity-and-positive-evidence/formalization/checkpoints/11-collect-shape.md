# Checkpoint 11: bounded regular output for the executable scan

`P13/CollectShape.lean` uses the distinct-key invariant, not an
assumption about the expanded blocks. Each key is a word of length
`c=3+|A||S|^2` and the positions of distinct keys inject into `Fin c → A`.
So there are at most `k=|A|^c` entries. Each renders from three factors
`P, U^(i+1), aQ`; the residual suffix gives one more factor.
All bases have length at most `c`. This checks exactly the
`3k+1` factor bound, and the aggregate theorem
`P13.Collect.normalize_regular` checks that the actual executable
scan lands in a fixed bounded regular language of polynomial growth.
The aggregate result also includes all preservation clauses.

The available cardinality proof treats all `3k+1` powers as free.
It does **not** establish the manuscript's sharper degree `k` or
the execution-time clause. For the sharp degree, pad to `k` slots
with empty words. Each slot has a short prefix, one powered short
base, and a short suffix. Only its one exponent needs a
`Fin (n+1)` coordinate: if its base is empty, replace the exponent
by zero; otherwise compare the slot length with the total word
length. The other coordinates are independently finite. Compose
this counting code with a regular expression for
`(Short · ShortStar · Short)^k · Short`. Canonical ordering is
not needed for the exponent count. For a bound on execution time,
count suffix copies, list search, cut selection on the fixed
block length, and expansion of the final powers separately.

Standalone result: ten smoke files and 67 audited declarations;
no `sorryAx` or warning.
