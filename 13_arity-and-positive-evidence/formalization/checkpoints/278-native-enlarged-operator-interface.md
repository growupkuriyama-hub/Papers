# 278 — Enlarged data in the native finite-set operator interface

Stage 9 learning.tex, enlarged-data lemma and reduced characteristic
sample theorem. Verified exact enlargement in the Finset interface of
OperatorTexts.Valid and OperatorTexts.Characteristic, rather than only
the standalone list operator of checkpoint 265. The witness transfer's
domain requirement is activated once the entire normalized old sample
has appeared; it does not assume the domain list for an arbitrary
earlier prefix contains those future witnesses.

Verified both cardinality and length-plus-one cost nonincrease under
length-preserving normalization. The sharp normal-basis bound separately
gives at most card(B) witnesses and cost at most (n+1) card(B), for any
bounded basis B containing the sample image. This isolates the finite-set
step of the revised unbounded-rank sample proof from its possibly much
larger preimage. Smoke tests check that an excluded preimage is not added
and that a non-injective normalization reduces cardinality.
Warning-as-error and four named axiom audits passed with no sorryAx.

Next: plug this interface into the exact normalized ordinary-code
construction for both unrestricted and capped domains, then prove the
required witness-domain inclusion from the grammar transform and its
derivation correspondence. This interface alone is not a validation of
the whole learning theorem.
