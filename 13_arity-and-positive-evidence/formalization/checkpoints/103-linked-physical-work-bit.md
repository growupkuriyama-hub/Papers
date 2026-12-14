# Checkpoint 103: a linked physical work-bit command

Target: provisional-final Paper 13 at `eba36a2d71f91c1d87789194d2d67562c5e8165f`.

- A driver on a small bank is lifted to any injectively selected
  columns of a wider interleaved bank. Projection commutes with
  each command's flag and written result, and larger-bank traces
  preserve every live column outside the selected set. This
  lifting theorem supplies an actual binary-tape replay with a
  prefix-space bound, not just register-level simulation.
- The numerical mask comes from the stored index on one subset
  of columns. The next driver uses that result in the same bank
  to divide a scratch copy of the packed word. It restores no
  arbitrary state and retains the original word untouched.
- A bounded physical probe moves within the first row, reads
  the low quotient bit and returns to the exact row entry. The
  linked program therefore reads a work bit from its stored
  numerical address without assuming an already prepared mask
  or already known old bit. Both possible observations and a
  deliberately wrong observation are checked on actual steps.
- The packed-step integration still needs the linked masked
  write, dynamic interpretation of the finite source control,
  head movement and register initialization. The proof of the
  outer physical counting machine is not yet claimed.

The immutable local snapshot and the manuscript/PDF are unchanged.

Verification: Lean 4.19 warning-as-error build, 98 smoke files,
1456 axiom queries, and all 211 immutable snapshot hashes passed.
