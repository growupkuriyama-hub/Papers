# Revised Lemma 5.3 and positive replacement

The live manuscript source for the arbitrary-cut proof is
`typing-sentinels-proof-en.tex` at manuscript revision 299f3926 (PR #440).
The local window and lot constants are now explicit. The number of actual
sites meets the greedy mass condition for every eligible 3t-code trial.
The frames selected in the initial short window keep their physical
replacement, width and coordinates in the full original periodic run.
The resulting central-binomial count is sufficient for
`local_period_bound_from_lots`, with the coefficient depending only on
the finite observer, base-word length and chosen corner exponent.

`local_power_representative` formally states the same-type,
distribution-equivalent positive-power conclusion with coefficient
`localPowerConstant`. The type-preserving choice never uses the empty
power, including when the full exponent is divisible by the period.
`Parse.exists_typed_shortest_bounded_height` relates the usual
lexicographic minimum in the unextended positive binary grammar to
the height bound needed here.

This is the new local lemma, not a proof that the complete evidence
bound of degree 30 already follows end to end. Next: blocks of common
length and greedy jumps to the last unchanged prefix type; apply this
lemma to each original jump, then combine the transient representatives
with the existing minimal-ideal reduction and normalized-CFG evidence
bounds. The previous checked degree remains a distinct historical result.

Validation: full P11 build, 138 warning-as-error smoke files, and full axiom audit with no `sorryAx`.
