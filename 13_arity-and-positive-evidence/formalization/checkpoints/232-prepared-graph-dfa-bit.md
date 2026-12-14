# Checkpoint 232: a physical prepared bit of the graph-to-DFA writer

The Stage-5 9.2 uses DFA emptiness directly. The older
`accepts_iff_reach` proves the reachability/DFA semantic bridge;
the second-stage DFA-to-typing writer is already verified.
This checkpoint supplies the local physical call for the missing
first stage.

- `graph_dimension_first`: computes the DFA width and the sizes of
  its transition table, final flags and output payload.
- `graph_dfa_encoding_exact`: the indexed transition bits and final
  flags, followed by the four unary fields, are exactly the canonical
  DFA representation, including the original start and dead sink.
- `graph_decode_first`: decodes either kind of output ordinal into
  the exact indices on a prepared binary bank.
- `graph_payload_bit_first`: reads the actual graph adjacency or
  final flag, computes the right numeric cell, and emits its exact
  requested bit through a physical write-only first-return call.
  The caller's sizes, running ordinal, start and alignment survive.

The finite executable test distinguishes a live edge, the sink
transition, and the three final flags; it is not used as an axiom
for the kernel-checked theorems. The complete first-stage loop and
blank-start writer are not yet certified. Their drafts encountered
kernel recursion depth when composing the large symbolic routines.
This does not reprove DFA emptiness completeness or NL=coNL.
