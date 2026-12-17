# Exact outgoing-arc check on the binary tape

Base: main after PR #409. Only Paper 11 formalization files are changed.

`Outgoing.outgoing_edge_iff` proves that a bounded accepting physical trace exists **if and only if** a genuine outgoing neighbour exists in the encoded explicit graph. The proof extracts the actual nondeterministic vertex from the first command, rules out early accepts, and proves that arbitrary choices cannot change the deterministic register-copy and graph-query endpoints. It checks the selected adjacency bit on the input tape, from any initial input position. The bank is prepared; no input-to-bank initialization theorem is claimed here. Identity arcs used by the indexed counting abstraction are not silently inserted in this check.

The new Lean regression proves both acceptance of a positive graph and rejection for **all choices** on an empty-edge graph. The previous physical simulations are retained.

Next: replace the accepting exit with a reusable successful step returning the chosen vertex, preserve the old current/target/counters in distinct columns, add an identity-arc branch or equivalent padding consistent with the indexed walk, and iterate it for a bounded walk. Then assemble survey and layer counting and eventually the implicit configuration-graph evaluator. This is not a full physical counting or NL = coNL proof.
