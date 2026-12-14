# Checkpoint 173: recover the four DFA source fields from blank

Source `86e202a2`. No manuscript files were changed.

- The three-field bank parser now accepts specified spans on a
  longer literal tape; the original three-field uses are unchanged.
  The four DFA source fields are proved to have these spans.
- `blank_dfa_source_first` starts with an actual blank tape, allocates
  its logarithmic-width aligned bank and reads the literal start
  state, width, alphabet size and state count. It keeps every other
  column unchanged (including the input-length column).
- The theorem gives the exact input head and actual first exit and
  includes bounded space for every prefix of that deterministic run.
  A regression instantiates the whole result with a nonzero start.
- This is exact on the concrete encoding of a DFA; it does not
  assert arbitrary malformed-source rejection or the whole output
  transducer.

Next: compose source-address preparation with the physical reads,
execute the numeric dead/reset/advance plan, and connect the selected
cell to the output-bit driver and the unary footer.
