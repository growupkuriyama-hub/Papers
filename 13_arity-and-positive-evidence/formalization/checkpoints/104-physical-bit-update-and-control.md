# Checkpoint 104: linked work-bit update and source control

Target: provisional-final Paper 13 at `eba36a2d71f91c1d87789194d2d67562c5e8165f`.

- A single physical binary-tape routine creates the mask, divides
  a scratch copy, reads the original bit and uses the actual
  returned finite-control tag to select a masked write. All
  addresses refer to the same interleaved bank. Set, clear and
  no-change cases are replayed in the executable tests.
- The source-state number can be moved into finite control by a
  fixed bounded decrement loop. The valid tag and the distinct
  out-of-range tag are exact. The observed input symbol, observed
  work bit and source control select precisely the original
  instruction. A product control frame keeps a caller flag
  throughout a physical callee trace without spending tape cells.
- A fixed command updates a recorded source-head address or
  returns a boundary failure (left at zero or right at the
  supplied limit). The processor's own input head is unchanged.
  The workspace bound is checked at each physical prefix.
- The complete source successor still needs to join the prepared
  work-state update, head movements and initialization; the
  virtual offset interpreter and outer physical counting proof
  remain separate. No change to the manuscript/PDF, sibling
  directories or the immutable vendored snapshot.

Verification: standalone build, 99 executable regression files, and
1,469 axiom inspections passed; no warnings or placeholders.
