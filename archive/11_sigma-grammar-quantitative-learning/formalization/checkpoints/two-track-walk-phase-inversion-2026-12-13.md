# Exact local acceptance inversion for the three walk sites

Base: main after PR #415. Only Paper 11 formalization files are changed.

`arith_site_iff` and `arith_padded_first` prove exact first-exit semantics of both arithmetic sites, with their costed bounded witness, and eliminate every early or choice-dependent shortcut. `adv_site_iff` proves that at the nondeterministic advance site every accepting continuation crosses an actual certified advance return; the advance command cannot accept internally. The decrement, comparison and advance handoff equations identify the physical next location and heads for each outcome.

Next: lift the prepared bank invariants across both sites, and induct on the numeric fuel to prove the whole-driver equivalence to `ExactWalk` and `Walk`. This checkpoint proves local inversion and handoff, not the variable-length walk overall.
