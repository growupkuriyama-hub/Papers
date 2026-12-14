# Checkpoint 127: physical counting-round control and exact nested call

Current target: 0649b246, Proposition 9.2.

- CountingRoundLayout and countingRoundDriver define the real eight-site
  dispatcher. It scans candidate targets in descending order, resets
  the inner sweep, checks its predecessor bit, and increments the next
  count only on a hit. A failed subcall does not advance.
- round_reset_reports exports three concrete aligned first exits, and
  round_reset_bank proves that they set the remaining ordinal count,
  counted total and hit flag to the required values while keeping the
  previous exact count and all unrelated outer columns.
- round_survey_call_sound inverts any bounded returning trace of the
  actual survey block. Its bit is the existential stuttering-edge
  predicate on the exact previous layer. round_survey_call_complete
  supplies the converse and preserves the outer accumulated count.
  These are proofs about the actual transition-table-driven call,
  not a hypothesized edge oracle.
- The standalone build and targeted axiom audit passed. The new
  regression checks eight finite dispatcher outcomes including
  acceptance, miss, hit and rejected return flags. Paper 11 source
  hashes and all manuscript files remain unchanged.

Next: use the generic observed-first-exit boundary law to connect sites
0,1,2,3,4,5,6,7 with a live round invariant. Prove the new cardinality
equals the count of targets with a true predecessor flag. Link this
round across layer depth, meter the complete witnessed computation,
and chain blank-start initialization. No claim of an end-to-end
counting round or complete Proposition 9.2 yet.
