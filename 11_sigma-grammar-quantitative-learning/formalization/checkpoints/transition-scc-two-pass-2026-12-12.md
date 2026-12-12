# Lean checkpoint: two-pass SCC decomposition

- **PROVED**: a first DFS's finishing trace respects source-before-
  destination maxima (in descending finish order) for every crossing
  component edge. The proof compares two disjoint reachability blocks
  in recursive scan semantics, not a supplied topological ordering.
- **PROVED**: a fresh root of the second DFS, in the reversed graph
  and descending finish order, discovers exactly its strongly connected
  component. The proof covers incoming arcs from previously visited
  components and permits parallel arcs.
- **PROVED**: assigning each vertex its reverse-DFS root gives equal
  identifiers exactly for mutual reachability. There is one write per
  emitted vertex. The two DFS traversals use at most
  2+2*roots.length+10*V+2*E+2*Erev abstract indexed-store operations.
- Next: graph materialization and labelled test from component IDs and
  diagonal marks to close the complete transition-input time bound.
  NL-completeness is still separate. No manuscript/PDF changes.
