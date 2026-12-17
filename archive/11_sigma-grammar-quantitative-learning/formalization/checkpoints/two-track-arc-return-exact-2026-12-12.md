# All physical arc returns preserve the exact live neighbour

Base: main after PR #411. Only Paper 11 formalization files are changed.

`CommandLoop.pending_of_boundary` extracts the actual final live configuration of a dispatcher at an accepting instruction. Unlike existential acceptance, it keeps that tape available as evidence.

`Outgoing.every_arc_return_is_neighbour` proves every bounded physical first return from a prepared bank, under arbitrary choices, exposes a genuine selected neighbour in the candidate column, the corresponding observed input position, and the left work delimiter. The bank width and all nonworking columns/extents survive. Together with `returns_chosen_neighbour` this is the exact reusable one-arc interface for explicit graph words. The new proof-level regressions extract the returned candidate and rule out any return on an empty-edge input.

Next: copy the returned candidate back into the row register (preserving the width and other live columns) and iterate the exact arc command. For explicit reflexivity, it is permissible to work with the representation `graphInput (graphArc A)` and `graphArc_iff`, but do not silently assume the original encoding already contains self-loops. Connect the indexed walk and then survey/layer loops. For the standard work-tape theorem, the implicit configuration-graph evaluator on the original input remains a separate step. Paper-specific coverage is unchanged; the independent NL = coNL proof is not yet complete.
