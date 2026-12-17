# Lean checkpoint: Proposition 6.3, paper-local complexity complete

- **PROVED**: both reductions use the same acyclic Boolean-matrix
  nonreachability polarity. On the input side the user supplies explicit
  ordinal transition tables, not their semigroup multiplication tables.
  Generated minimal ideals are proof-only: the two-way theorem requires
  no ideal or element enumeration in its input.
- Table -> DAG: a fixed mixed-radix codec maps configuration vertices
  bijectively to ordinals. The two emitted endpoint indices correspond
  to start and accept. The indexed predicate checks the same edges using
  a tail-recursive letter scan and a bounded decrement test. The emitted
  graph is acyclic, and (F) holds exactly when start cannot reach accept.
- DAG -> table: a constant-register scan of the Boolean matrix computes
  the number of edges and can re-find any requested true cell without
  keeping an edge list. Its indexed emission agrees with the checked
  trap/done/finish/two-reset transition matrix. An input DAG is negative
  for reachability exactly when the emitted table satisfies (F).
- The emitter configurations have checked bit envelopes 75*b+23
  (table -> DAG) and 26*b+3 (DAG -> table) for a power-of-two input
  dimension envelope 2^b. The model uses read-only indexed input,
  a fixed number of bounded words, elementary integer comparisons,
  addition, multiplication, and quotient/remainder on bounded words,
  label scans and write-only ordinal output. These arithmetic operations
  admit the usual logspace implementations; this is not a complexity
  claim for running Lean's general evaluator.
- Together with the previous deterministic linear-time RAM result, the
  manuscript-specific part of Proposition 6.3 is checked. The usual
  NL-completeness of DAG nonreachability (a consequence of completeness
  of DAG reachability and Immerman–Szelepcsényi) remains standard
  background; there is no new Lean axiom for it and no claim to have
  formalized a general TM/NL library here.
- Regression: actual matrix edge count, indexed edge selection,
  emitted cell, prohibited start-to-accept jump, and the complete
  failure-to-encoded-path direction on a two-state example.
- Remaining numbered result: optional companion-operator Corollary
  7.1. Manuscript, PDFs and other papers unchanged by this checkpoint.
