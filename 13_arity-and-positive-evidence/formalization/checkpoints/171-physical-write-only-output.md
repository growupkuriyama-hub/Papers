# Checkpoint 171: write-only output on the binary tape compiler

Source `86e202a2`. No manuscript files were changed.

- A fixed two-track source may emit a bit using only its current
  control, input symbol, work symbol and selected choice. Output
  is never an input to any subsequent step.
- `emit_packet` proves that the compiled binary program emits only
  at its actual decoded action, using the choice sampled at that
  microstep. The other three microsteps are silent.
- `extract_output_packets` preserves both final state and emitted
  word. `binary_output_accepts_iff` checks arbitrary accepting traces,
  including an acceptance in a partial final packet. Padding a
  halted computation produces no additional output.
- Actual physical regressions distinguish early silent steps, choice
  sampling, two emitted bits, and padding after acceptance.

This is the generic physical output mechanism. It does not yet run
the specific Fleischer–Jack address-generation controller.
