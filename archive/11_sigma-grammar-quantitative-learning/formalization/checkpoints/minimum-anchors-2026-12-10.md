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

## Why the intrinsic proof works

In a finite monoid, if a = u(xa)v, then for every n we have
a = (ux)^n a v^n. Choose n>0 with v^n idempotent. Multiplying
the last equality on the right by v^n gives a v^n = a. Thus
a = (ux)^n a = ((ux)^(n-1)u)(xa). In the original observer, such
a two-sided factorization exists for every ending minimum-ideal
anchor a, including when the other prefix x is the fresh identity.

For an old prefix P_i and the all-short prefix Q_i ending at the
same protected anchor, it follows that P_i = z Q_i. Once two
indices i<j have the same pair (P_i,Q_i)=(P_j,Q_j), let R be the
ordered product crossing precisely the selected shortened gaps.
Then Q_i R=Q_j=Q_i, so P_i R=z Q_i R=z Q_i=P_i=P_j. The original
prefix before i and suffix after j are therefore valid without
any cancellation in the ambient semigroup. The bound is larger
than |H| but still fixed with the observer. No edit to the paper's
Rees-coordinate proof was needed.

The common block width and a common positive idempotent exponent
are chosen from the observer before the grammar. The all-types
result therefore requires only a forest-prefix certificate family
as an additional observer-level assumption. No numbering credit
was given for the incomplete Theorem 7.1.

## Regressions and next handoff

`CFGMinimumAnchorSmoke.lean` instantiates the algebra in a Rees
semigroup with a nontrivial sandwich matrix over the nonabelian
group of permutations of three points, changing anchors from
different columns. It also checks the negative left-recovery
control outside the minimum ideal and exact same-label replay of
a shorter child while freezing the right sibling. The build log
records the complete project and axiom checks.

Next: bounded forest-prefix existence (Simon/Kufleitner), and
the conversion from representatives to an equivalent display
with polynomial typed thickness. Handle nullable raw inputs and
the characteristic-sample/semantic-lock interfaces explicitly.

Coverage against the concurrent manuscript update PR #324 is 9/24
(previously 8/23). Corollary 7.5 for the companion word operator was
added independently and has not yet been formalized. Proposition 7.4
and its proof source did not change in that update. Keep the actual
augmented grammar and same-label typed parses explicit in the eventual
evidence transfer, rather than deriving it from the representative
statement alone.
