# Lean checkpoint: linear reverse reachability

- Rebased to main a46556f. Formalization-only.
- **PROVED**: the multi-source adjacency-list DFS mark semantics,
  an exit trace with a single emission per newly marked state, and
  an exact operation count. The run relation models indexed marks
  and adjacency cursors; a trace denotes writes to an output stream,
  not copying or concatenating Lean lists at runtime.
- **PROVED**: when initially empty its marks are exactly the states
  reachable from its seeds. On the reverse pair graph with the
  diagonal as seeds, off-diagonal marked pairs are exactly the
  mergeable pairs. Every run costs at most
  1+2|Q|+(2|Sigma|+4)|Q|^2 with prebuilt reverse rows of at most
  |Sigma|*|Q|^2 entries.
- Next: the first-pass DFS exit-order argument and the reversed
  second-pass proof for strong components; connect construction of
  the pair adjacency representation and the final labelled scan.
  Neither the full time bound nor NL-completeness is yet marked checked.
