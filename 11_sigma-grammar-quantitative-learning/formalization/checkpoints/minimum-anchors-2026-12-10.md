# Alternating anchors (Proposition 7.4)

Baseline: main 1ee9531 (PR #323). Formalization only.

Verified in Lean: intrinsic finite left stability; any two prefixes
ending at the same fixed minimal-ideal element are left multiples of
one another; a nonempty replacement interval preserves the complete
ambient product by comparing the ordered old/new prefix values in K×K.
This uses |K|² gaps, instead of the manuscript's |H|. Both are
observer-only constants. No Rees coordinates or global group
homomorphism are postulated, and the product need not commute.

Next: transport the interval to an actual same-depth antichain of CFG
subderivations with simultaneous same-label replay. Then bound the
length of the shortest augmented derivation and restore the original
distribution. Do not count Proposition 7.4 complete yet.

Second checkpoint: the word splice keeps fixed pieces and the last
unpaired position unchanged; normalized fragments record the old and
strictly shorter alternative at each selected subderivation.
`Deriv.frontier_replay` reconstructs a genuine expanded-literal
derivation with the exact new yield, through both sides of each binary
rule. Selection excludes branches already ended at that depth.
The uniform length argument and final restoration are in progress.

Third checkpoint: Proposition 7.4 is complete on its positive binary
CFG interface. The best expanded-literal parse has at most |N|(|S|+1)
nodes on a path. Its long subtrees, all of minimal-ideal type after
adding the short outside literals, number at most 2|K|² at any depth.
The uniform bound is (1+4|K|²|N|(|S|+1))T. Restoring the conservative
literal additions and using the same original reaching context proves
full distribution equality, not merely a matching type.

The outside bound and this reduction are joined in
`all_type_representative_of_forests`. The forest premise and final
evidence transfer are still separate.
