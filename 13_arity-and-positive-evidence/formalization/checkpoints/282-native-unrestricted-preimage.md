# 282 — Exact unrestricted preimages for the reduced sample operator

For the arbitrary-rank version of enlarged data, the domain is all
words. The executable native Finset supplier enumerates words up to
the maximum length observed so far; anything longer cannot normalize
to an observed word. Lean verifies that the result is exactly the
union of the original data and the preimage under the real
length-preserving normalizer. All old witnesses are in the candidate
domain once their normalized images have been observed. This is a
finiteness check, not a polynomial-time enumeration claim.

Lean 4.19 warning-as-error, two finite tests and the named axiom audits
passed with no sorryAx. The final unbounded-rank learner must still
connect its independent rule-test cap and characteristic witnesses to
this exact data reconstruction.
