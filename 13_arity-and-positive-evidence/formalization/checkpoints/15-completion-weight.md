# Checkpoint 15: shortest tested completions (Lemma 4.1)

Checked `P13.Completion.context_determines_weight` at arbitrary positive
arity up to the substitution bound. The substitution morphism and the
observation morphism are different parameters. Context and slot
alignment is proved using one explicit list of letter/hole tokens:
a pattern literal contributes only a fixed letter, while each hole
belongs to one slot segment. This allows adjacent slots, and allows
a fixed context gap to straddle a slot boundary. The two tuple
occurrences need not choose the same slot segmentation.

A slot's completed observer value (including positivity) is preserved
by componentwise equality of observer types. Independently, the typed
distribution equivalence from a shared accepting context preserves
membership in the original language. The witness context itself does
not have to pass the tests. Thus one can replace the heavier tuple in
the shortest completion, leaving all slot tests and membership true,
which contradicts minimality. The word-length arithmetic is explicit.

Regression: two adjacent slots test for distinct Boolean observer
values and have a positive letter between the holes; both components
are lengthened independently at equal observed type. A negative
control rejects the wrong Boolean type. No grammar/NFA packing,
shortest-parse height, or simultaneous completion polynomial bound
is inferred here.

Next: define the linear nondeleting rule evaluator, and formalize
an epsilon-free NFA path factorization through the output templates.
At each child component the same pair of annotated states must be
used in both the child run and the corresponding jump. Use this
equivalence for the contraction argument of Lemma 4.2.

Standalone result: twelve smoke files and 91 audited declarations;
no `sorryAx` or warning.
