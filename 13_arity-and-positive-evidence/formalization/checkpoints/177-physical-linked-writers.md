# Checkpoint 177: connect write-only subroutines without changing their output

Source `86e202a2`. No manuscript changes.

- A link transfers the real heads and tape unchanged; its sole
  intervening action emits nothing.
- `linked_writer_first` gives the composite first-exit trace and
  proves concatenation of the two subroutine outputs on that trace.
  Compiling the same trace preserves the full bit string, exact end
  configuration and original per-prefix bank bound.
- A concrete nested link writes the three fields 2, 0 and 3 on the
  physical binary writer with no extra switch events. The result for
  arbitrary supplied fields is not inferred from that finite check.
- Standalone build, linked writer regression, four named axiom checks
  and all 211 immutable hashes pass.

Next: instantiate arbitrary three-field output, allocate the output
register width and run the dead/reset/advance cell controller.
