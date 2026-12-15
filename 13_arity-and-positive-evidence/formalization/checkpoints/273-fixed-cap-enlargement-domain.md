# 273 — Bounded product domain for the fixed-cap learner

Stage 9, learning.tex, Corollary 'Reduced samples at a fixed cap'.
Verified the enumeration of products of at most k factors from a bounded
base list. Empty padding allows exactly (base.length + 1)^k enumerated
tuples before the length filter. Every intermediate spelling has length
at most k*l when the base words have length at most l. Products of length
at most l cannot have a factor longer than l, so access to a bounded
list of the otherwise infinite basis suffices.

Verified that scanning this enumeration and deduplicating gives exactly
K union the domain-restricted preimage of K under the supplied
length-preserving normalization. This is not enumeration of all input
strings of length l. Smoke cases exercised padding, a length cutoff and
a positive and negative preimage. Warning-as-error and the four named
axiom checks passed; no sorryAx.

Still open: instantiate the bounded base with the actual regular
normal-form basis and alphabet; track the normalizer and native operator
work, and verify the fixed-cap proof's single-letter terminal block
normalization/sample transfer. This checkpoint proves the finite domain
enumeration and preimage, not the entire corollary or revised learning
theorem.
