# Paper 13: complete Lemma 6.3

Manuscript snapshot: `eba36a2d71f91c1d87789194d2d67562c5e8165f`.

The exact current construction, using five symbols and both concrete
outer pads, is untyped one-hole substitutable. The checked statement
is `P13.Lower.padded_substitutable`; it includes any equal or unequal
factors and arbitrary cuts (including empty cuts). No test equality
or type equality is assumed for exchanges. The instance
`TestCode.subOne_target` covers every independent substitution typing.

1. `source_band` takes the maximal common source exterior. The two
   inner bands have different first and last tokens, at least three
   tokens each, and are source-substitutable.
2. The literal prefix cannot extend over the first complete differing
   tag, and the suffix cannot extend over the last. A common physical
   factor contains the marker of the second band token. Its other
   occurrence gives an exact translated character offset.
3. The strict pad bounds imply that both incomplete tokens are real
   encoded tokens rather than pieces of the pads. The last tag of the
   first token and the first tags of all subsequent tokens recover
   the whole band in the other occurrence.
4. An independent free-monoid splice theorem checks all four
   possibilities for the literal cuts to lie inside/outside that band.
   Replacing the whole source band therefore replaces exactly the
   literal factor, including any unchanged fragment of padding.

Next: finish the literal RHS grammar, the padded start and positive
rule-use thickness (linear in the source depth), then assemble
(iv)⇒(i) of Theorem 2.4. The proof has not yet certified those
presentation bounds or the rest of Theorem 2.4.
