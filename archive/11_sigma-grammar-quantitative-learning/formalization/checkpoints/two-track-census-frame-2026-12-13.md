# Every returning physical census preserves its caller's live bank

Base: PR #431. Only Paper 11 formalization changes.

The checked survey returns at the odd left delimiter with a valid same-width bank and the caller's source, depth, query, round counter and prior count unchanged. This covers arbitrary bounded first-return choices in both edge and target modes. The invariant carries index+count≤N at loop entry and the strict bound after decrement before inclusion. Once the index is exhausted, its wrapped value is irrelevant. Only the index, count and flag columns are scratch among the odd columns; the final flag read is allowed to change that scratch column.

The proof inverts padded command returns, uses exact arithmetic and inclusion contracts, and applies BoundaryRun.invariant to the actual accepting state. The compare reads its destination without changing it, so the live prior count is preserved even though it occupies that destination slot. Tests include a physical first return and generic Lean checks that extract each protected column.

Next: implement the outer checked round (querySlot descends; roundSlot accumulates). Before each census copy ev dim to indexSlot and reset countSlot and flagSlot. Verify the two guessed membership outcomes by the returning edge census, increment roundSlot only on true, and reuse the proven preserved bank. At round end transfer roundSlot to priorSlot and advance depth. Finally add the blank-start setup, an explicit end-to-end time bound if desired, and the implicit configuration-edge evaluator on the original input. The main paper's numbered results are unaffected; the standard full fixed-tape NL = coNL program is not yet complete.
