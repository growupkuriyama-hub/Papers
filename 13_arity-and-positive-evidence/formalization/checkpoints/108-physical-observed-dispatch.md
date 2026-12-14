# Checkpoint 108: dispatch from actual source observations

Baseline proof target: `eba36a2d71f91c1d87789194d2d67562c5e8165f`.
Independent revised manuscript inspected at `cbe872fa9dcacd8b104ec838ebddd32a2d6e2c2a`.

- The original-input read now has a first-exit proof, derived from
  its stable physical return state. Its observation remains in
  finite control while the work head returns to the previous
  bank, preserving that bank and the stored input address.
- The same actual run also reads the work bit at the recorded
  index. The work word survives; the mask is ready for the write.
  A further linked step selects the original program's instruction
  with the original choice symbol, and keeps the old work bit in
  finite control. Neither observed symbol is supplied externally.
- Separately, finite instruction dispatch connects to a prepared
  update with successful and failed recorded-head moves and both
  terminal outcomes. Wider head banks preserve all caller columns
  not used for the two addresses or shared scratch. The regression
  checks different original input bits, different old work bits,
  and a wrong expected dispatch.
- The revised Exchange statement writes a pure O bound in place
  of the exact bound. One site and two zero allowances satisfy its
  hypotheses vacuously, so a uniform multiplicative reading needs
  a positive allowance or an additive constant. The exact earlier
  estimate proves the revised expression when the sum of the
  allowances and the nonterminal count are positive. The fully
  uniform envelope covers the zero case as well. The Lean proof
  supplies the one-site positive grammar, substitution promise,
  all stated premises, and the failure of a zero right-hand side.
  Both intended applications already use positive allowances.
  No manuscript files are altered; the earlier empty-deletion caveat
  remains unchanged in the current text.
- Next: link the observed dispatch to a write using the already
  prepared mask, then move the recorded heads and serialize the
  successor from the resulting banks. After that, build physical
  virtual-edge calls and connect the indexed counting controller.

Verification: standalone build, 106 executable regression files, and
1,504 axiom inspections passed; no warnings or placeholders.
