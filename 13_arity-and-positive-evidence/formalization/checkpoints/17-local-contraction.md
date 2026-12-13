# Checkpoint 17: the equal-weight case at one parent–child edge

`MCFGPureUnary.lean` gives the actual good-rule premises explicitly:
the components of each child occur in index order and no two adjacent
variables in an output row come from the same child. Aligned rows
remain nonempty. A letterless unary rule therefore has exactly one
variable per output row, and linearity equates the fan-outs. Order
identifies these rows with consecutive component indices; no
permutation is silently accepted.

`MCFGContractionWeight.lean` connects this to the parse measures:
every child tuple has strictly positive total length; a parent has
at least a child's weight and strictly more tree nodes. If the
weights are equal, arithmetic excludes every sibling subtree and
every written letter. The checked theorem
`Tree.equal_child_preserves_tuple` concludes equal fan-outs and
componentwise equal yields with the proper dependent casts, not
merely equal lengths. A negative control exchanges two components
of a linear unary rule and checks that it is not ordered.

The concrete `ATree` now retains a chosen endpoint map at every node.
The forward and backward proofs preserve the actual underlying tree,
so nodes and yields do not change when an annotation is chosen.

Next: encode a root-to-descendant path (context with one subtree
missing) to compose the local comparisons, and plug a descendant
with identical full annotation into its higher occurrence. In the
weight tie, use the component tuple equality already checked here
to preserve the *same* global word. The global shortest-parse height
bound remains unproved at this checkpoint.

Standalone result: fourteen smoke files and 110 audited declarations;
no `sorryAx` or warning.
