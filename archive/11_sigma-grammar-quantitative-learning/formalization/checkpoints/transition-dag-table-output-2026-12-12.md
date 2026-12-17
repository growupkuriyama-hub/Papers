# Lean checkpoint: ordinal hardness-output table

- **PROVED**: each emitted table cell matches precisely the semantic
  DAG hardness reduction after bijective renaming of states and labels.
  In particular the output graph preserves the two distinct reset
  labels, including parallel edges. The mask by the old edge's source,
  finish column, and trap/done behavior are checked.
- **PROVED**: for a DAG supplied by distinct edge records, the ordinal
  table fails (F) iff the original target is reachable. The same emitted
  table satisfies (F) iff the target is not reachable.
- **PROVED**: row-major emission computes a cell using at most one
  original edge record. Offset and register quantities have the verified
  bound 10*b+3 bits for a power-of-two size envelope 2^b, in the
  fixed-index arithmetic/read/output model.
- **PROVED**: the forward configuration graph for testing (F) is
  acyclic. The phase number plus remaining fuel gives a strict integer
  rank on every edge; graph nonreachability is exactly (F).
- Next: connect the symmetry of the two reductions to explicit bounded
  ordinal emission of the forward configuration graph and the usual
  complexity-class interface. No manuscript, PDF or other paper edited.
