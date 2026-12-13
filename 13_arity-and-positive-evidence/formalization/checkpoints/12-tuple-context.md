# Checkpoint 12: one context, one class at arbitrary arity

`P13.TupleContext` gives the current §2.1 semantics: positive
components, precisely one positive gap between consecutive holes,
and arbitrary exterior words. It defines simultaneous filling,
typed distribution equality and the promise up to an arity bound.
The generic model agrees with `SubOne` and `SubTwo`, including
the existing notions of context application, at arities one and two.
An executable check with three holes tests the placement of both
internal gaps.

The central Lemma 2.1 is checked for every arity: a shared accepting
context cannot accept two distinct representatives of pairwise
inequivalent classes at one type. The total-length version and the
three-corners implication are also checked. Lemma 4.1 still needs the
shortest tested completion/slot interface; its preservation premise
should come from actual replacement into slots. The MCFG grammar and
observer product, independence of several slots, and all downstream
evidence bounds are not certified by this checkpoint.

Continue with the sharper finite coding and runtime items in
checkpoint 11; then use this tuple interface for the annotated MCFG
and completion proofs. Do not apply one-hole distribution arguments
to higher arities without an explicit bridge.

Standalone result: eleven smoke files and 72 audited declarations;
no `sorryAx` or warning.
