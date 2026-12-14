# Checkpoint 148: a complete blank-start run on represented tables

Source target `777d73eb`. The physical membership part of Proposition 9.2
has an end-to-end theorem on canonical encodings; the general machine
closure and complexity of the printed reduction remain separate.

- `blank_aligned_first` links the original blank initializer and rewind
  to one physical work-head step. The bank is unchanged, aligned at
  the first row, and the input head is on the left marker.
- `compiled_blank_footer_test` composes that deterministic initial
  trace with the complete physical counting loop on the same tape.
  With a validated footer and `DensePrefix x w d`, acceptance within
  the stated work bound is equivalent to `TableCondition d).
- `short_blank_footer_test` bounds an accepting binary witness by the
  polynomial configuration count. This does not bound time on every
  nondeterministic branch.
- `short_blank_standard_table_test` instantiates the representation
  for every positive-dimensional table, and `fleischer_jack_blank_test`
  transfers the printed hardness polarity to this blank-start run.
  It does not certify a logspace output transducer.

Next: sound syntax, dimension and cell-range rejection on arbitrary
inputs, enforce the space cutoff in the standard-machine interface,
and complete the resource proof for the Fleischer–Jack emitter. Do not
label the proposition complete from the represented-input theorem.
