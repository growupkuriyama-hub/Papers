# Negative resolution of the uniform-degree question (A7)

For every d≥2 take letters a_0,...,a_{d-1}, with s(a_i)=i in the
d-element chain under maximum. Take the independent two-element test
recording the presence of any letter other than a_0, accepting its
absence. Only the unmarked idempotent is exposed and its fibre is unary.

For K=2^n give a_i weight K^i. A word is legal if the weight strictly
before each letter is divisible by the weight of that letter. Let L be
the legal words of weight K^d. A factor occurring in L with maximum
letter index i imposes exactly one congruence on the starting weight
mod K^i: a letter of maximum weight forces it, and every other internal
condition is then automatic because all weights divide K^i. Equal-type
factors in a common context therefore have equal weight and the same
required start residue. Suffix positions are unchanged on replacement,
so L belongs to Sub_1(s).

Set B_0→a_0; B_i→a_i | B_{i-1}^K for 1≤i<d, with start
B_d→B_{d-1}^K. Implement powers by n binary doublings, using the
last doubling at the head. This is exactly L. On an aligned interval
of weight K^i either the sole letter is a_i (when allowed), or every
letter weight divides K^{i-1}; no letter can straddle a K^{i-1} cut.
Split there and induct. Size O(dn), rank two, reduced. To visit a
specified rule descend through one child at each higher level using
single letters in other B-blocks. At the target level use ≤K letters
(single-letter children) or its terminal rule. Thus thickness ≤dK,
including all intermediate doublings. Height O(dn).
The sole passing word is a_0^(K^d). Its distribution has no other
pure power (identity context), and ρ_L(a_0)=∞ by testing a suffix
of K^d−1 letters. Hence no uniform exponent in thickness or in
N+h+τ can work as s varies, even with a two-element observation.
The right action of the chain has exactly d distinct positive image
sizes (one for each index). Linear growth in the number of image sizes
in IMAGE.md is necessary up to constant factors in degree.

This also shortens the binary example of Appendix A.6: use weights
1 and 2^m with total 2^m·2^n, so the same residue proof applies.
The two scales are independent. The example concerns independent
observations for d>2; it does not oppose the diagonal degree estimate.
