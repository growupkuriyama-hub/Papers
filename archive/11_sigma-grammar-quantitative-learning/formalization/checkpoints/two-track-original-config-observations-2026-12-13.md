# Literal source-configuration observations

The physical binary-tape program now performs the three observations
needed to choose a source-machine instruction. Given a prepared bank,
it decodes the stored control number into a finite tag, seeks the
original input head (including both end markers), and reads the work
bit addressed in the packed word. The bit-reading program computes its
own shift count from the supplied width-minus-one and work address.
The actual input head remains at the observed symbol for the next
literal instruction. The packed word and all non-scratch columns are
unchanged; an out-of-range control number produces a distinct tag.

The first-return theorem includes an explicit step bound and a
bound on the physical work head at every prefix of its run. Regression
tests check the two end markers, a true input bit, wrong-bit detection,
and out-of-range ordinals. The projected word is not used as an oracle.

This is not yet an implicit-graph simulator: it does not validate and
extract arbitrary packed configurations or apply updates to all
configuration fields, and has not been wired into the counting verifier.

Validation: full P11 build, 146 warning-as-error smoke files, and full axiom audit with no `sorryAx`.
