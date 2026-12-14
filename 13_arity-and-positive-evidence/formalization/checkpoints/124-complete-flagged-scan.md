# Checkpoint 124: exact complete flagged ordinal scan

Current target: 0649b246, Proposition 9.2. From a prepared bank,
every actual first return of the flagged scan now has the correct
counted subset and physical accumulated hit bit. Both probe modes
are verified, including the genuine oracle call in neighbour mode.

- The exact bank invariant keeps source, target, depth, expected
  count, remaining ordinal, accumulated count and the bit distinct.
  Each arithmetic update preserves the untouched bank data.
- at_return_bit_iff makes the returned bit unique from the actual
  tape rows and aligned heads. The count/choice/copy controls and
  nondeterministic walk call preserve an arbitrary return postcondition.
  The hit-update witness is uniform in the eventual return configuration.
- full_flagged_scan_post verifies every descending count/flag branch
  and the converse construction. Count equality alone allows a subset,
  with output bit exactly the disjunction of its tested vertices and
  the incoming bit.
- flagged_first_return_exact_count states the contract for the outer
  induction: if the supplied count is the actual layer cardinality
  and the input flag is false, the returned bit is exactly the
  existential hit bit of the layer, and that return exists. It is
  physically read from the output bank.
- Standalone build and targeted axiom audit passed. All Paper 11
  snapshot hashes are unchanged. The count-only binary and flagged
  two-track regressions exercise the unchanged fixed command tables.

Next: preserve the outer round's extra counters across the complete
flagged scan, then consume the exact returned bit to link one counting
round. Carry the count invariant across all rounds, meter the actual
successful calls, and initialize the bank at blank start. Do not mark
the overall standard-machine Proposition 9.2 complete yet.
