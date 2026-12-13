# Checkpoint 16: exact MCFG parse and NFA annotation equivalence

The rule evaluator consumes every child component exactly once
(linearity is a permutation of all dependent component indices).
Every output row is nonempty and all components substituted into it
are positive, so every evaluated row is positive. There is no
restriction on how different children interleave. The equality
`sum_rule_weight` proves that the output tuple's total length is
the letters written by the rule plus the total lengths of all
child tuples.

The equivalence `Rule.annotation_iff` splits real NFA paths at
letters and at component boundaries, using the resulting path
fragments to define exactly one pair of endpoints per component.
Across different output rows, tags cannot conflict: the tag keys
are precisely a permutation of the full list of child components,
which has no duplicates. Conversely, locally consistent jumps and
child paths splice into a run. At the recursive tree level,
`Tree.annotated_iff_runs` proves the equivalence on the *same* parse,
and `annotation_card` checks the (Nq^{2f}) bound on the label set.

A regression checks a rank-two rule interleaving four components
to make `ab#cd`, an actual run and its coherent endpoint
annotation, plus the rejection of an incorrectly placed letter.

The result does not claim Lemma 4.2 is complete. Next:
1. Introduce explicit run-annotated trees (the current predicate
   merely asserts the annotation exists) and ancestor paths.
2. Plug a lower subtree into an equal annotated label. The product
   still accepts, while weight decreases weakly. In the equality
   case use positivity and the actual rule ordering constraint:
   every bypassed node has one child and no literals, fan-out
   cannot decrease down the path, and equal endpoint fan-out forces
   each bypassed template to be the ordered identity. The new parse
   then produces the same word with strictly fewer nodes.
3. Apply finite distinct-label counting. Separately construct the
   linear-size epsilon-free automaton for independent slot patterns
   when transferring this bound to the multi-slot theorem.

Standalone result: thirteen smoke files and 100 audited declarations;
no `sorryAx` or warning.
