# Lean checkpoint: streamed certificates and inductive counting

- **PROVED**: a streamed verifier for failure of (F) on ordinal
  transition tables. The graph test is equivalent to three bounded
  walks, with initial pair, diagonal endpoint, two letter labels,
  current pair, and countdown held in the scratch layout. The walks
  themselves are never stored. The register configuration count is
  4*|Q|^7*|Sigma|^2 and the table index calculation is bounded.
- **PROVED**: the inductive counting kernel for nonreachability.
  Scan each old vertex once, nondeterministically choosing some
  positive witnesses. If their count equals the true previous layer
  size, the scan has counted the whole layer; the adjacency flag is
  then exact. A nested scan computes the next layer's size, starting
  from one, and the final survey rejects target membership after
  |Q|-1 rounds. Soundness and completeness are both checked.
- The cardinalities and scan-counter bounds are formalized for fixed
  register layouts. These are reference verifier semantics, not a
  formal reduction into an existing Turing-machine complexity library.
- **Pending**: bind the failure verifier to its encoded configuration
  graph, formalize streaming emission of the DAG reduction table,
  and assemble the logspace reduction and class-level conclusion.
  Thus Proposition 6.3's deterministic bound is complete, but its
  NL-completeness portion is not yet counted. Corollary 7.1 is separate.
- Regression: nonreachability is certified in a directed two-state
  example but not in the reversed direction; the parallel-reset
  negative input admits three streamed path witnesses.
- Manuscript, bilingual PDFs, and other papers untouched.
