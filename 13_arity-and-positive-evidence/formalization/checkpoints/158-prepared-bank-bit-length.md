# Checkpoint 158: physical binary width of a prepared register

Source target `d87cc0a5`; Proposition 9.2 is not yet fully formalized.

- `bitLengthDriver` compares an unchanged input column to successive powers
  of two, starting at one. The returned counter is exactly the least
  exponent with a larger power. This includes zero and exact powers of two.
- `bit_length_until` verifies the arithmetic invariant and exactly
  `4*Length.width a+5` register commands (including initialization).
- `bit_length_first` replays those commands on the actual two-track bank,
  with explicit debit, all-prefix space, aligned return, both markers
  preserved and no writes outside three selected columns. It assumes the
  bank has one more row than `Length.width a`, ensuring the last power fits.
- Physical regression cases use zero, one, two, seven and eight, with
  nonzero initial scratch data. They check the input column and both
  markers on return.

Next: use this call on copies of `states-1` and `payload.length`, check both
width inequalities before the numeric suffix, and clear the scratch
columns. Whole-payload range validation and standard-machine closure
remain separate tasks.
