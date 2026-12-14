# Checkpoint 170: exact numeric output scheduler for the printed reduction

Manuscript source `86e202a2`; no manuscript changes.

- `numeric_job_exact` computes the local read plan using only ordinary
  integers: zero is dead, live vertex (1+nq+k) decodes by division
  and remainder, and the final two labels issue identical reset jobs.
- `numeric_cell_value` gives the exact emitted transition value using
  only the selected final flag and, for a successful advance, one
  transition record. The last layer and mismatched layer are dead.
- `fj_numeric_encoding_exact` shows that a single ordinal counter
  enumerating payload bits, followed by the three unary fields,
  produces exactly the canonical input of the unrestricted diagnostic.
  `fj_output_address_envelope` gives the resulting counter bound
  (2^{6\ell+3}) for a source length fitting (\ell) bits.
- Concrete controls include a dead source, a successful advance,
  mismatched and last layers, the two reset aliases, and complete
  emitted word equality on a small DFA.

Remaining: physically execute the numeric-address plan and write the
serialized bits without storing the output. The exact indexed word
is a specification, not an actual logarithmic-space transducer.
