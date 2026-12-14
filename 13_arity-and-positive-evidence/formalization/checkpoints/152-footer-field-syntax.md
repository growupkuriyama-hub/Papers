# Checkpoint 152: the physical unary syntax gate on arbitrary input

Source target `777d73eb`. The full malformed-input controller is still
open; this checkpoint closes the individual footer field.

- Starting from a ready bank and bounded counter, the original
  physical field reader returns if and only if it has a preceding
  zero. When all preceding bits are ones, it reaches the input's
  left marker and actually rejects. On those inputs no choice trace
  can produce a field return, even without a work-space cap.
- The semantic footer parser returns exactly on words with at least
  three zeros; it consumes the three rightmost separators.
- The physical regression pairs an actual successful return with an
  actual rejection on a missing separator.

Next build a unique-exit specification at the rightmost zero for each
physical field and compose three calls, including zero, one and two
separator failure branches. Then link physical positivity/width/shape
checks and iterate the verified cell-range check over the payload.
Keep the valid encoded input theorem separate from this closure proof.
