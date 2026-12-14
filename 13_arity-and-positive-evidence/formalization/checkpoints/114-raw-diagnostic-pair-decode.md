# Checkpoint 114: raw diagnostic pair decoding and physical guard routing

Proof baseline: `eba36a2d71f91c1d87789194d2d67562c5e8165f`.

- The running diagnostic ordinal is decoded on the actual tape by
  subtracting the two reserved codes, extracting eight remainders,
  and retaining the phase quotient. The concrete fields and order
  agree with the established diagnostic vertex codec. The cost of
  the divisions is bounded explicitly in the input ordinal and
  bank width.
- The same decoder runs on any selected sub-bank. Two disjoint
  layouts permit two raw running ordinals to be unpacked in one
  sequential call, preserving both outputs and every other column.
  The scratch column need not be initialized. The numerical tags
  0 and 1 correspond to the accepting and starting vertices,
  respectively; the latter is not a rejecting state of the
  diagnostic graph.
- A physical guard tree executes its comparisons and branches to a
  supplied leaf job without changing the prepared field registers.
  The running-to-running tree selects exactly the appropriate
  letter, scan, constant-true or constant-false job. The old and
  new packed fields have an explicit register-to-guard connection;
  zero countdown disables a read guard regardless of the wrapped
  predecessor value.
- Replays run the actual binary code on small ordinals, including
  a nonzero phase, wide raw-ordinal subtraction and unpacking,
  unchanged neighboring columns, and an intentionally wrong
  decoded digit.

This is not a complete physical edge oracle: the immutable caller
board, register preparation and leaf-query output convention still
need to be composed with all reserved-code cases. The outer physical
counting controller remains open.

Verification: standalone build, 115 executable regression files, and
1,595 axiom inspections passed; no warnings or placeholders.
