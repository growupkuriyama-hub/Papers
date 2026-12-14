# Checkpoint 236: one concrete physical graph output cycle

For either the transition-table or final-flag interval, a single
`graph_payload_cycle_first` now runs both actual procedures: it writes
the one exact output bit, then increments the persistent ordinal and
returns with the complementary continue/stop tags. The work bank has
the same width, both delimiter locations, and all graph invariants.
This uses the size-parametric `link_aligned_silent` and
`second_exit_at_right` lemmas rather than simplifying the instantiated
sum controller.

`certified_ordinal_payload` generalizes the original generic metered
loop to an arbitrary compositional step-cost predicate. In particular
`ordinal_payload` derives exact ordered physical returns without a
uniform local debit, and the original numeric theorem is unchanged.
Checkpoint 235 provides a global polynomial alternative when the
completed, space-bounded deterministic program accepts and outputs.

The single physical cycle and the abstract iterations are verified.
Instantiating the concrete all-bit loop still hits a Lean kernel recursion
limit; the graph footer and blank-start output closure are also not
claimed. This does not invalidate the manuscript-specific Proposition 9.2
interface checked at checkpoint 235.

Both affected modules built, with the graph-bit and DFA-payload-loop
smokes passing. Three named kernel audits contain no sorryAx, and the
211 dependency snapshot hashes still match.
