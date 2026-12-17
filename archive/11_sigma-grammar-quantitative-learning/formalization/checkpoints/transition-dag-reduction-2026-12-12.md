# Lean checkpoint: the transition-input decision

- **PROVED**: From explicit letter actions, the canonical semigroup of
  all positive composite actions is finite, the induced typing is onto,
  and its graph is the supplied transition graph. The model does not
  require a chosen initial state, acceptance condition, or minimal DFA.
- **PROVED**: A failing transition table has a graph witness with two
  labelled internal edges, two return paths, and a path to the diagonal.
  Each of these three paths has length at most |Q|^2-1. This follows
  by cycle deletion on the ordered pair graph; parallel labels remain
  distinct. This is the witness bound, not yet an NL machine proof.
- **PROVED**: Both directions of the paper's DAG reachability reduction
  to the failure condition. The encoded graph has two extra states
  and three extra labels. On an unreachable-target input, the source
  cone and the trap stay safe; pairing done with a safe state forbids
  merging. A reset always produces a pair that is diagonal or of that
  safe/done form. Hence a returning mergeable pair would have to use
  a reset-free cycle, impossible by acyclicity. On reachable input
  the two resets witness parallel internal labels for (source,done).
- Regression: an edge false->true accepts that orientation, rejects
  the reverse orientation in the same automaton construction, and
  yields the asserted bounded branching witness.
- **Not yet checked**: the linear reverse-search/SCC implementation,
  the machine model for the path guesses, a logspace streaming bound
  for emitting the reduced table, and closure under complement.
  Proposition 6.3 remains partial in the numbered result tally.
  No changes were made to the English/Japanese sources or PDFs.
