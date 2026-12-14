# Checkpoint 219: graph reachability to DFA nonemptiness

Use (n+1) states for an (n)-vertex graph: its vertices and an
absorbing failure state. There are (n) letters, named by the
requested destination. A request follows its edge if available;
otherwise it enters the failure state forever. The sole final state
is the target vertex. The two literal directions prove that there
is an accepted word exactly when there is a path, including the
zero-edge case. No acyclicity assumption is needed.

`canonical_graph_output_exact` then uses the existing *physical*
second-stage writer on the literal canonical DFA encoding. Accepted
output has exact graph nonreachability polarity. This checkpoint
does not yet compile the first-stage graph-to-DFA writer, nor
establish general NL-hardness or the complementary class theorem.
