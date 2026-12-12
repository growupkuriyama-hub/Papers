# Binary-tape counter instructions

A register occupies a delimited run of little-endian payload symbols on the
four-symbol work tape. The verified compiler turns each source program
into an ordinary fixed binary instruction table. Its specification begins
with a preformatted register and does not assume that initialization has
already been implemented as a program.

- `compiled_counter`: modular increment and decrement return their exact
  carry/borrow flag, including both wraparound cases and the empty register.
  `increment_value` and `decrement_value` certify the numerical identities.
- `compiled_sweep`: zero testing does not change any work bit; reset writes
  zero to every payload bit. The final flag equals nonzeroness for zero-test.
- Every macro keeps the input head unchanged, restores the work head to the
  left delimiter, and writes neither delimiter nor any neighboring register.
  For width W, the witness uses at most 8W+8 physical transitions.
- Regression checks execute the binary table with a nonzero base address and
  input position, recording both neighboring cells, both delimiters, and the
  overflow/underflow result.

A complete controller still needs the layout initialization, arithmetic
between registers, the input-address and graph-lookup routines, and linkage
of macro actions into the verifier's fixed program. This checkpoint does not
assert class-level NL = coNL or modify the paper.
