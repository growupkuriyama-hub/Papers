# Exact arc-check return with a live selected vertex

Base: main after PR #410. Only Paper 11 formalization files are changed.

`TwoTrackAcceptReturn` converts the original acceptance instruction into a returned control tag without moving either head or rewriting the tape. Both extraction and replay are proved, with the same prefix space bound, from arbitrary finite first-return traces and from the exact preacceptance boundary.

`TwoTrackOutgoingReturn.outgoing_return_iff` proves that this concrete mixed command can return exactly when there is a genuine outgoing neighbour. `returns_chosen_neighbour` gives a bounded witness for every specified neighbour and proves the chosen index stays in its live register. Every other column outside the four explicitly used columns, the bank width, and exterior work cells are preserved. It returns at the graph bit and the left work delimiter, not an abstract representation of the graph.

The executable test selects a nonzero candidate and verifies that the result bits, work and input positions, and return tag are preserved; wrong result, non-edge, and out-of-range controls fail.

Next: extract the precise destination/tape contract for all first returns (the existential converse is already proved), then permit the indexed identity edge, copy the returned vertex into the next current register and iterate a bounded walk; later assemble survey and layer loops. The implicit configuration-graph evaluator from the original input is still open. Do not claim full physical counting or the independent NL = coNL proof is complete.
