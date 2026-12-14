# Checkpoint 225: endpoint averaging and the exact ordered graft

Target: the Stage-5 source in PR #707 (English and Japanese).
No manuscript files changed. Checkpoint 224 retains its theorem;
its Markdown now displays the window cutoff argument correctly.

- Lemma 5.4: `endpoint_average` double-counts good triples in
  all r-subsets, then partitions the triples by their two endpoints.
  Their middle sites inject into the middle set for that pair.
  It returns an actual pair with the cross-multiplied bound
  `n-2 ≤ 3 * choose(r,3) * middle_count`; no division, floor,
  or unstated strictness. The existing `exchange_bound` checks
  the crossing geometry, hypotheses, and numerical envelope.
- Appendix C.1, Step 4: `ordered_batch_change` starts with the
  actual grammar replay. It produces the literal order of the
  grafts and records the collected distribution, the exact monoid
  type, the span, and strict positive savings in a single witness.
  The only commutations assumed are at the minimum gap and actual
  observed gaps, never at a gap difference. The existing batch rank
  and diagonal degree-eight results check the downstream bounds.
- Lemmas 6.3 and 7.9: the Stage-5 textual changes agree with the
  existing `source_band`, `recover_destination_band`,
  `padded_literal_replacement`, and the positive-support
  guard used by `forces_inclusion` and `identifies`.
