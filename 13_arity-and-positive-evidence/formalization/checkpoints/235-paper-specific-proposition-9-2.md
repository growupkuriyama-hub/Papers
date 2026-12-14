# Checkpoint 235: the paper-specific interface of Proposition 9.2

Target for Proposition 9.2: current sources at 503359b1, whose English and
Japanese comparison files agree with the Stage 5 version at b0f324b9.
No manuscript, PDFs or dependency snapshots are changed by this checkpoint.

- `raw_positive_typing_in_logspace` gives one actual nondeterministic
  binary work-tape program with a single affine logarithmic space bound on
  every prefix and exactly the positive typing language. This membership
  direction does not assume NL = coNL.
- `raw_dfa_emptiness_reduces_to_positive_typing` verifies a single
  deterministic binary write-only transducer. It terminates on every
  raw input, stays within a single logarithmic-space bound on all prefixes,
  and produces only outputs whose positive typing verdict agrees with
  literal DFA emptiness. Malformed source and target encodings have
  explicit semantics. The known polynomial successful runtime witness
  remains available from checkpoint 216.
- `proposition_9_2_relative` packages the conclusion with **explicit**
  standard premises: hardness for the stated DFA codec and closure of
  logarithmic-space reductions under composition. Neither is asserted
  as an axiom, or counted as independently reproved. The actual pair
  graph bound `transition_test` in the manuscript's table-cell model
  remains checked and unchanged.

The auxiliary graph-to-DFA writer can later discharge part of the DFA
completeness premise independently of its citation, but is not used to
prove the paper-specific interface. Its blank-start execution and general
configuration-graph composition must not be marked complete by this
checkpoint.

The reusable `WriterCall.deterministic_accept_small` and
`deterministic_accept_polynomial` also verify a global route to the exact
stream's time bound. A checked deterministic first return yields a
polynomial-length accepting trace at an affine logarithmic cap without
assigning a numerical bound to each local routine. The bound holds on
all prefixes and shortening preserves the output on all accepted traces.

Verification: both changed modules build with warnings as errors;
Proposition92CoreSmoke, DiagnosticStandardSmoke, TotalRawSourceWriterSmoke
and ReachabilityGraphBitSmoke pass. The six named audit entries depend
only on the usual Lean axioms, without sorryAx. All 211 original snapshot
hashes match.
