# Checkpoint 189: write the entire reduction table from blank

Source `86e202a2`. No manuscript changes.

- The initialized payload loop and the three-field footer are
  connected as real writer calls. Their combined output is the
  exact literal serialized Fleischer--Jack table, including header
  conventions and all delimiters.
- The existing blank-source allocator supplies sufficient space for
  every read, all output dimensions, and the entire index range.
  The width and capacity are proved from the actual source length,
  not assumed of an externally supplied bank.
- `fj_blank_emitter_first` starts at the real blank tape and uses
  the actual source header, dimension phases, rewind, and complete
  writer. It proves the exact stream and a bounded first exit on
  every canonical source DFA input, including zero input letters.
- A regression instantiates the width bridge at the smallest state
  count and zero letters. This is not a test of arbitrary malformed
  sources. The final proof still needs acceptance and the standard
  deterministic binary closure/polarity.

Next: add an explicit final accept transition, prove exact
binary output and polynomial time, and connect the target test.
