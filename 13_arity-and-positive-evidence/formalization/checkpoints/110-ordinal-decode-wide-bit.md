# Checkpoint 110: decode physical ordinals and protect unused columns

Proof baseline: `eba36a2d71f91c1d87789194d2d67562c5e8165f`.

- One physical controller classifies the ordinal in a register:
  zero and one are accepting and rejecting return tags; anything
  else runs the actual active decoding program. It strips the
  reserved-code offset, performs all three linked divisions, and
  returns the original packed work word, work address, input
  address and source control. No field is supplied to the finite
  controller. Membership in each kind agrees exactly with the
  packed configuration relation, while terminal codes park and
  leave the tape unchanged.
- The decoder uses a supplied bank already holding the ordinal,
  radix parameters and cleared scratch. Both the binary prefix
  bound and exact callable first exits are proved. Replays cover
  both terminal codes, the least active ordinal, all four nonzero
  fields, and an intentionally wrong field.
- The physical bit reader and mask arithmetic now operate in any
  eight injected columns of a wider bank. They preserve every
  other column. This allows a target configuration to stay live
  during source observation, without repeatedly copying between
  separate banks. The regression places the sub-bank away from
  column zero and checks a protected target column.
- The active decoder and the level-109 prepared transition have
  separate bank layouts. Next, put the dispatcher, mask patch,
  recorded heads and target-field comparisons on one wide bank,
  populate the source fields from the decoder, and prove the
  virtual-edge controller. No blank-start positive NL decision
  or full-paper completion is claimed.

Verification: standalone build, 110 executable regression files, and
1,527 axiom inspections passed; no warnings or placeholders.
