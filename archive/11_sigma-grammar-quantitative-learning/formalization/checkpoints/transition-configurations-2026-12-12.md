# Lean checkpoint: configuration graph and both verifier polarities

- **PROVED**: construct the three-phase streamed verifier's configuration
  graph, with one saved ticket, current pair and bounded counter.
  The phase invariant tracks successful previous walks and the prefix
  already read in the current walk. Reachability of accept is exactly
  the three bounded-walk predicate. The number of graph vertices is
  3*|Q|^5*|Sigma|^2*(B+1)+2 with countdown B.
- **PROVED**: an executable local adjacency predicate, implemented by
  register equality tests, one decrement guard, and a scan of the
  original letter table, recognizes exactly the graph edges. Encoding
  destinations as labels extends it to an explicit letter-action
  graph with a fresh rejecting sink, without adding accepting paths.
- **PROVED**: the positive (F) condition is equivalent to successful
  inductive counting for nonreachability of accept in this graph.
  This connects the two proof kernels without invoking complement
  closure as a Lean axiom. Resource accounting still has to bind the
  graph producer and graph-input simulator to a logspace model.
- Still open: logspace emission of the hardness reduction table,
  and stating/composing the reductions at complexity-class level.
  Corollary 7.1 is independent and also remains open.
- Smoke: an actual three-phase accepting computation; guards against
  a counter increase, skipping a phase and premature acceptance.
  No English/Japanese manuscript, PDF, or other paper changes.
