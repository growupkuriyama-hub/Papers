# A graph edge query from the actual blank binary tape

The input is a concrete word: three zero-delimited unary fields for
the number of vertices, source and target, followed by the square
row-major adjacency matrix. The fixed program starts blank, discovers
the input length, populates the binary parameter bank, and returns the
actual source-to-target edge bit in finite control.

- `graph_fields` and `graph_read_data` verify the concrete input
  layout and the exact head position of each matrix entry.
- `relative_query_replay` computes a relative matrix offset in a
  bank and seeks from the current data origin; it consumes only the
  temporary counter and accumulator. No stored absolute header
  address or host-language indexing is assumed.
- `compiled_blank_graph_query` joins the initializer, header decoder,
  address arithmetic and physical read. The size, vertex names and
  bank width are runtime data. Every physical prefix lies in the
  same logarithmic space envelope. Input length, zero, and graph
  width columns survive this initial query.
- Binary-machine regression flips the source and target of an
  asymmetric graph, exercising both return bits from genuinely blank
  work tapes.

Next: retain the source/target in their own columns, rewind and skip
the header to recover the data origin for subsequent queries without
overwriting the bank, and use those calls in the counting controller.
This is one designated edge query, not the whole graph counting
verifier or a validator for malformed graph words. Manuscript and
PDFs are unchanged.
