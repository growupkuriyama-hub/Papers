# Checkpoint 157: the actual diagnostic gates both length and positivity

Source target `d87cc0a5`. The uniform arbitrary-input diagnostic and
Proposition 9.2 are not yet complete.

- `positiveDiagnosticSuffix` advances to the first work row,
  performs the three guarded positivity comparisons, and steps back
  to the numeric initializer's original entry head. The input head
  is unchanged, and only `productScratch` can be clobbered.
- `positiveGuardedFooterMachine` runs this suffix after the actual
  shape guard. A delimited footer with either the wrong payload length
  or any zero dimension cannot be accepted. The same machine is exact
  on every validated represented table.
- Three malformed examples fulfill the length identity and each
  violates a different positivity constraint; the full program's
  rejection is instantiated in Lean.

Next: physically validate the width bound, execute the strict range
test at every encoded cell, clear validation scratch, and connect
syntax plus all validation failures to the standard uniformly bounded
machine. Checkpoint 153 gives the syntax phase on all input strings,
154 the guarded handoff, 149 the exact selected-cell range contract,
and 150 the local emitted-bit proof (not the physical transducer).
