# Checkpoint 187: physically emit any addressed bit of the reduction

Source `86e202a2`. No manuscript changes.

`fj_payload_bit_first` now runs all of the following on one
physical bank: scratch initialization from the persistent ordinal,
payload address decoding, source job splitting, data-dependent
guards and literal reads, numeric cell packing, and emission of
the exact one bit that the mathematical reduction specifies.
The theorem holds for every in-range index, for each represented
source DFA. It carries a true first exit and protects the ordinal
and footer values for the outer writer.

The input and workspace fields must be prepared. This is a complete
random-access payload-bit subroutine, not yet the looping or
blank-start reduction. The regressions check source/destination
placement and the four important protected fields. Previously
verified component tests cover the binary bit writer itself.
