# Checkpoint 240: canonical explicit graph to DFA from a blank binary tape

The manuscript target is `f40b35a7`: since `ed4ea097`, the
introduction and bibliography changed, not the numbered mathematics. The English and Japanese numbered
rosters agree; all 52 numbered theorem/lemma/proposition/corollary
labels match the coverage table. No manuscript, PDF or Paper 11 file
is changed.

* `prepared_graph_stream_contract` instantiates the executable
  controller's exact single-cycle proof for all remaining positions,
  using a compact contract over an abstract controller dimension.
  The loop is the existing physical loop, not an abstract indexed
  replacement. This removes the former kernel-recursion obstacle.
* `prepared_graph_payload_contract` links the transition block directly
  to the final-flag block. Their canonical concatenation is exact at
  every index, including the boundary and the dead sink's flag.
* `graph_blank_prepare_first` validates the actual blank-bank startup
  on a canonical explicit graph: load input counts, compute output
  dimensions, rewind input to zero and position the work head on
  the bank. `graph_prepared_writer_first` appends the four unary
  fields without storing the emitted payload.
* `graph_standard_writer_on_canonical` compiles this whole writer to
  the ordinary binary model. The logarithmic workspace bound holds
  on every prefix, all successful executions have exactly the
  canonical DFA output, and a polynomial-length successful trace
  exists. The polynomial is obtained by the earlier deterministic
  configuration-count theorem, not a new per-bit timing assumption.

This covers canonical explicit-graph input. It neither compiles a
general input machine's implicit configuration graph into an actual
read-only graph nor proves general composition of logspace transducers.
Those still separate this result from the independent standard
DFA-emptiness hardness theorem used by Proposition 9.2. Positive
membership and the physical DFA-emptiness-to-typing reduction remain
as checked in checkpoint 235.

Verification: whole standalone root build through checkpoint 240, five
focused smoke files (including two boundary/length cases in the new
one), eight named axiom checks without `sorryAx`, and all 211 frozen
source hashes. The complete regression run has not yet been recorded.
