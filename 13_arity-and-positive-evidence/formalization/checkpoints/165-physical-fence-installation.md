# Checkpoint 165: find and physically install the fence

Manuscript source `e6851d8f`. This is the frame-preserving installation
phase to use after the input-dependent blank workspace allocator.

- `installFence` starts at the old left marker on a packed bank with
  an unmarked extra track. It scans the first bit of each packed cell
  until the actual right marker. It then writes the extra-track fence
  at the last legal guest bit, walks back to the left marker and
  returns at its original heads.
- `install_packed_bank_fence` proves preservation of the complete guest
  tape, not just the bank cells, an exact command count and an
  all-prefix bound. The finite control is not given the number of
  rows, and the routine includes a zero-cell bank.
- The test harness executes the physical source on zero, two and five
  packed cells and checks the entire local tape and the restored heads.

Next: lift the actual blank allocator's binary first exit through the
extra track, and concatenate allocator, installer and guarded guest.
Do not yet claim unrestricted blank-start space or physical reduction
output.
