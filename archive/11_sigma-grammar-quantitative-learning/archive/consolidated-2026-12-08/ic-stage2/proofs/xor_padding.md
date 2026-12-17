# Affine higher-arity terminals with an actual unary reset

**PROVED.** The XOR/XNOR-plus-unary-reset result extends to an actual
affine terminal \(G\) of any finite arity with at least two essential
coordinates, together with an actual unary constant reset \(R\).
It holds on any onto two-state observer containing these two symbols.
This proof pads the other coordinates by a common literal leaf, and
explicitly treats the resulting off-axis cuts. It is not a claim that
Lemma 7.3 transfers through arbitrary substitutions of term operations.

## Padding transfer for the compact affine code

First work with the one-leaf source witnesses of
[xor_reset.md](xor_reset.md), with actual source symbols \(F,R,a\) and
assume the available-anchor hypothesis there. Let \(G\) be a fresh
symbol of arity \(r\ge2\) and fix distinct active positions \(i,j\).
Replace every \(F(s,t)\) by a \(G\)-node with inflated \(s,t\) in
slots \(i,j\) and the literal leaf \(a\) in every other position.
Map \(R\) and \(a\) literally. Write \(\iota\) for this injective map
on trees and its natural extension to contexts (hole intact).
Assume that the \(i,j\) slice of \(G\) with all other arguments set
to \(h(a)\) is exactly the source \(F\). Thus \(\iota\) preserves
every ground type and preserves the full term function of an
inflated exterior one-hole context. For \(r=2\) there is no padding.

Here a padding address is a leaf in any inactive slot of an inflated
\(G\)-node. All other addresses are source addresses, called exterior.
The path of any accepting outer ground context fixes its hole's role:
a step into an inactive slot is recognizable from the node label and
child index and is necessarily the last step. Such a hole always
takes \(a\). For an exterior hole, accepting decompositions correspond
exactly to source decompositions under \(\iota\). For two distinct
exterior ground operands that share such a context, the source
substitutability gives equality of exterior distributions. Neither
operand can be \(a\): in the source proof of ground cuts, off-spine
shared environments determine an identical subtree, and \(a\) as the
terminal spine anchor cannot share a ground context with a different
spine suffix. Thus neither gains extra padding applications; ground
substitutability holds **untyped** in the padded language.

In rank one let \(K[Z[t]],K[Z'[t]]\) be accepting completions.
If the first hole is a padding leaf, both factors are empty. Otherwise
the following exhaustive cases apply.

- **Both factors are positive and stay exterior.** Their distributions
  correspond exactly to source distributions: their path has only
  active slots and their fixed siblings are padded source siblings
  and the prescribed inactive leaves. Such factors cannot have a use
  at a first padding hole. Apply source substitutability.
- **Both factors enter a padding position.** Their final step into an
  inactive slot is syntactically fixed, and in every occurrence it
  takes the literal \(a\). Apply ground substitutability to \(Z[a]\)
  and \(Z'[a]\) in the shared \(K\), then use their singleton plug sets.
- **One positive factor enters padding and one stays exterior.**
  The shared plug has to be \(a\). The source cut proof implies that
  a positive exterior factor used with plug \(a\) has singleton plug
  set, **except** for the one-step \(R\) factor at a tag atom \(R(a)\).
  To verify the assertion directly: if it ends on the source spine
  with \(D=a\), it contains the maximal terminal marker; if it
  ends off spine after starting on the spine, its plug set is
  singleton by the turn/anchor argument. If it starts off spine,
  an \(F\)-step with plug \(a\) cannot occur in a tag (every immediate
  child of its \(F\)-nodes is \(Q_j\)). A longer off-spine factor
  has the unique plug proved in the tag analysis. The only remaining
  positive case with nonsingleton plug set is a single \(R\) step at
  the atom. Its completed ground subtree is \(R(a)\) and its common
  \(K\) fixes a first mark off the source spine. The ground cut
  analysis forces the same completed subtree in any other exterior
  completion of \(K\). But a factor that cuts a padding leaf necessarily
  contributes a \(G\)-node within its completed subtree, so cannot
  give \(R(a)\). This excludes the exception from mixed comparisons.
  In all other mixed comparisons the completed trees share \(K\)
  and their plug sets are the same singleton, giving equality.
- **One factor is empty.** If the other stays positive exterior,
  it would give a shared source application with the source identity.
  The untyped source substitutability then gives distribution equality,
  impossible for a finite nonempty language: repeat that positive
  context on the shared plug to obtain arbitrarily large accepted
  trees. If the other enters a padding slot, then \(t=a\); the two
  completed ground operands would share \(K\) but one would be \(a\)
  and the other contains a \(G\)-node. This is impossible by the
  stronger ground property for \(a\) proved above.

The full padded language is therefore untyped substitutable at
sorts zero and one. Types of trees are preserved. The filtered
competitor is again typed substitutable by the output-fibre
argument. Padding only changes the terminal-node costs by a fixed
constant factor and applies injectively to all source exterior
subtrees, thus preserving both lower bounds.

## Applying the transfer

Choose any two essential coordinates of the actual affine \(G\).
Fixing all other coordinates to a common leaf value gives a slice
\(F(x_1,x_2)=x_1\oplus x_2\oplus\delta\), with \(\delta\) depending
on the observer and leaf value. If some ambient leaf \(a\) has
\(h(a)\ne y_0\) or \(G(h(a),\ldots,h(a))\ne y_0\), the source anchor
\(a\) or \(F(a,a)\) is available before padding. Apply the transfer.

Otherwise every leaf has value \(y_0\) and
\(G(y_0,\ldots,y_0)=y_0\). By onto-ness a minimum-size tree of value
\(1-y_0\) has some root \(H\) with all child values \(y_0\) and
\(H(y_0,\ldots,y_0)=1-y_0\). This terminal is different from both
\(G\) and \(R\). Use a hypothetical leaf \(\alpha\) of value
\(1-y_0\), taking the binary slice of \(G\) with \(\alpha\) in the
padding slots. Apply the first argument on \(\{G,R,\alpha\}\) and
then the Stage 1 fresh-root lemma to replace \(\alpha\) by the actual
depth-one tree \(H(a,\ldots,a)\). The lemma applies to the finite
full and filtered witnesses, and all grammar and DAG bounds carry
over. No new terminal occurs in the final witnesses.

The extension does not cover having only a constant frame of rank
greater than one or an affine symbol with just one essential input.
In particular it makes no claim about using a padding-induced
constant slice as a physical substitute for the unary \(R\) glyph.
