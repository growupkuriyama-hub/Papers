# Checkpoint 241: prepared DFA writer reusable with a verified record reader

The current bilingual source is `a85f0ab6`. The changes since `f40b35a7`
explain the positive-data idealization and Gold's motivation in the
introduction. The numbered mathematics is unchanged. The graph
writer work remains internal.

* `GraphQueryContract` describes the only graph-dependent call:
  from `(mode,row,letter)` in the bank it writes the exact record bit
  and returns at the same heads and width, preserving the caller
  columns. The raw input length and the number of graph vertices
  are independent parameters. The old literal reader satisfies the
  contract, and the concrete cell and ordinal-bit theorems now
  instantiate the generic proofs.
* `query_graph_stream_contract` and
  `query_prepared_graph_payload_contract` compose those actual calls
  through both complete modes and preserve the physical frame.
  Specialization to the existing literal reader gives the same
  physical payload controller. The joined result is wrapped with
  abstract dimensions so the kernel does not normalize a large
  dependent controller to compare it with an equivalent spelling.
* `query_prepared_graph_writer_contract` appends the physical footer
  and gives exactly the canonical DFA encoding, given a prepared bank
  and proved read contracts. For a singleton graph with no edges,
  two constant readers satisfy these contracts on any raw tape,
  including the empty input, without a graph encoding.

There is no assumption that the implicit configuration-graph reader
already exists. Its next task is to unpack the outer time layer and
the two bounded configurations from the requested graph record, check
the layer relation, produce the exact local edge bit for an arbitrary
fixed machine, preserve the caller bank, and initialize the bank from
its raw input. The generic logspace reduction-composition theorem is
also separate. Neither standard premise in Proposition 9.2 is closed
by this checkpoint.

The cumulative audit at checkpoint 240 completed with 2,451 named
checks and no `sorryAx`. For the present changes, the whole root built,
the focused reader/writer and loop smokes passed, all ten named
audits had no `sorryAx`, and all 211 frozen-source hashes matched.
The separately running full smoke suite was not yet recorded as
complete when this checkpoint was prepared.
