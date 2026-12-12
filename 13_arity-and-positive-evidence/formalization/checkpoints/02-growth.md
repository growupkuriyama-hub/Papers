# Checkpoint 02: two growth interfaces

The internal-letter pigeonhole is checked at exactly
`3 + Fintype.card A * Fintype.card S ^ 2` letters. Typed prefixes
and suffixes are proved positive separately. The equal-letter
collision exposes the two cuts with the length-one common anchor;
the middle between the two occurrences is allowed to be empty.

Failure of the restricted-test condition yields an injective
mapping from `Fin n → Bool` into positive words for every positive
n. They all have one exposed type, hence lie outside the safe
ideal, and all have length d*n for a fixed positive d. The
singleton-separation theorem supplies the one-hole witnesses.
This is the growth lower bound on the universal spelling relation,
not yet the independently typed exponential lower bound for
grammar presentations.

Next: finite, length-preserving lexicographic normalization and the
subsequent bounded-regular-language and runtime arguments.
