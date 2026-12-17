# Literal source instructions and address moves

- A literal binary-tape computation selects the original finite-control
  program instruction using the actual input symbol and actual packed
  work bit. The injective return tag retains the two directions, write
  bit and next control, or the accept/reject status. Conversely every
  first return arises from a legal source choice at the same input head
  and leaves the expected protected registers unchanged.
- A separate physical register routine updates a head address with the
  source model's finite-endpoint semantics. It takes at most two complete
  ALU scans. Both out-of-range moves preserve the addressed register
  instead of wrapping. The exact result and arbitrary first returns are
  verified, with marker and prefix space preservation.
- A single observation can also return every choice in one finite
  table (depending on the fixed source program, not input length).
  The packing/unpacking inverse and the physical first exit are checked.
  The physical tests include different source choices, invalid control
  tags, correct and swapped movement fields, and both address boundaries.

Next: compose the chosen source instruction, two checked movements, and
the actual packed write at the *old* work address into one
`WorkTape.packedStep` contract; initialize/copy scratch registers and
transmit the finite control result. Then deterministically iterate over
the fixed choice table and compare to the target packed configuration.
Choosing a single matching transition nondeterministically is not a
valid implementation of the false branch of the virtual edge bit.
Configuration-field splitting, the virtual graph reader and a full blank
initialization link to the counting machine remain open.

Validation: full P11 build, 149 warning-as-error smoke files, and full axiom audit with no `sorryAx`.
