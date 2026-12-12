# Exact re-entrant dispatcher for heterogeneous physical commands

Base: main after PR #405. Formalization only.

`TwoTrackCommandLoop` builds one finite controller which enters a command, waits for its actual first exit, and then either accepts, rejects, or starts another command. The branch reads only what is under the two heads; it preserves the current work cell and can move each head by at most one. Backward jumps are allowed. `compiled_driver_iff` characterizes bounded physical acceptance in both directions by a run through those command boundaries (or an explicitly allowed command-local acceptance).

`TwoTrackCommandPad` embeds commands with differing finite-control sizes into the common dispatcher. The embedding preserves all individual choices, first-exit states, prefix head bounds, and tape data. Unused control addresses cannot be reached from an embedded state. Both directions of the padding first-exit contract are proved.

The smoke test executes a backward loop alternating two differently sized commands. It checks positive iterations, parity, an invalid input bit, and a rejected branch choice. This is not the graph counting loop.

Next: instantiate the dispatcher with concrete commands for physical guessing, checking the graph-size bound, copying row/column registers, and checking adjacency. Connect their return specifications to the indexed walk/survey/round execution. For the general theorem, compose later with an implicit configuration-edge evaluator, not a materialized dense graph.
