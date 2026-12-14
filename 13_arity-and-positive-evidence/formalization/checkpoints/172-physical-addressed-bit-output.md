# Checkpoint 172: actual physical output of one indexed work bit

Source `86e202a2`; no manuscript edits.

- Starting with a prepared numeric register and an index, the actual
  bank program computes the bit and writes it once on the independent
  write-only channel. There is no output during the observation
  subroutine or the handoff.
- `physical_write_work_bit_first` preserves the original value and all
  unrelated columns. It names the returned control, both markers,
  exact frame, and all-prefix space plus explicit time.
- `binary_write_work_bit` is the literal binary replay, with the same
  singleton output and actual returned tape. Tests physically emit
  both true and false bits from three prepared value/index pairs.

The result assumes the numeric value and selected bit index have
already been prepared. The automatic ordinal loop, source-side
arithmetic for that value, and full reduction remain open.
