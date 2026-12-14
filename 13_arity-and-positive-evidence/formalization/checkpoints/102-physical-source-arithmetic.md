# Checkpoint 102: physical arithmetic for packed source transitions

Target: provisional-final Paper 13 at `eba36a2d71f91c1d87789194d2d67562c5e8165f`.

- A binary-register divide/remainder routine executes on a finite
  bank. A failed subtraction changes only the temporary column.
  Successful subtractions update the remainder and increment the
  quotient. It is exact at an in-range positive divisor, has a
  physical first return, and charges all work-tape prefixes.
- Repeated physical doubling turns an index into a power-of-two
  mask. With that mask prepared, another bounded binary program
  divides the saved word and reads the low quotient bit directly
  from its first row. The returned tag is exactly the requested
  bit of the word. The prepared physical bit patch writes precisely
  the specified packed bit. The original input observation also
  works directly with an address in an interleaved bank.
- The ordinal used in the actual source transformation reduction
  now has exact mixed-radix equations for its work contents, work
  head, input head and control. The observation-driven tick is
  equal to the existing packed step, including both halts and
  either out-of-range movement. These statements identify how
  to link the checked physical primitives; they are not a claim
  of an already linked physical successor or counting controller.
- Executable tests perform division and both outcomes of a packed
  bit read on actual work-tape steps, including a wrong-tag negative
  control.

Reuse: two sources, `WorkTapePackedArithmeticWrite.lean` and
`TwoTrackPackedWriteCommand.lean`, migrated from Paper 11
`6708787b9782bebefcc732a637892b41d2751224` with imports adjusted.
The immutable local snapshot and the manuscript/PDF are unchanged.

Verification: Lean 4.19 warning-as-error build, 97 smoke files,
1445 axiom queries, and all 211 immutable snapshot hashes passed.
