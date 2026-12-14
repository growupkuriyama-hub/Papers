# Checkpoint 174: compute input addresses and read the selected DFA record

Source `86e202a2`. No manuscript changes.

- The bank performs multiply/add/increment operations to compute the
  actual input-head address, including the leading end-marker offset.
  The final-flag route computes `n*m*w+p+1`; the transition route
  computes `(p*m+a)*w+1`. Only designated scratch columns can change.
- `dfa_addressed_final_first` runs that address plan, seeks and returns
  the selected literal final flag. `dfa_addressed_transition_first`
  runs its own address plan and reads the entire selected transition.
  Both proofs link the physical first exits and prefix space bounds
  on the same tape.
- The regression checks both address formulas and the usable capacity
  on a three-state, two-letter bank at the rightmost state.
- Standalone build, scoped regressions, six axiom inspections and the
  211 immutable snapshot checks were run.

Next: connect these calls to the arithmetic and branching scheduler,
then emit its selected value bit-by-bit and append the three fields.
