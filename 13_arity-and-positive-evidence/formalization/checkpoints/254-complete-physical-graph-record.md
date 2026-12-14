# Checkpoint 254: exact physical records, including the caller frame

For a prepared implicit bank the actual machine now computes the
whole graph-record bit in both modes. It checks the clock, handles
idle and terminal cases, decodes an active source, observes the
real input and work symbols, and executes the fixed finite
choices without receiving a local-step oracle.
`implicit_physical_graph_query_first` returns the exact bit
of the virtual layered configuration graph and preserves the
writer's full high-register frame outside its query scratch.
The low work columns are private to the reader.

The original-input head and work-bank position return aligned.
Physical regressions exercise a non-idle live edge, a terminal
nonedge, a stuttering edge, the final-flag record and an incorrect
answer control, on an empty original input. Its selected metadata,
input ordinal and live high writer registers are checked as well.
The scope remains Paper 13 formalization; no manuscript or PDF
changes. Full output-stream integration and the standard
composition/preimage theorem are still open.
