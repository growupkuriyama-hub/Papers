# 64: Corollary 7.2 and the representative side of Theorem 2.3

Target: fixed manuscript `eba36a2d71f91c1d87789194d2d67562c5e8165f`.
Base: merged PR #542.

- In a genuine good-MCFG tree frame, the distinguished component
  holes occur once each, in order. Another child's positive yield
  supplies a concrete letter between otherwise adjacent component
  runs. This proves the gap claim in each row at arbitrary rank
  and fan-out, not just for binary trees.
- The single start row gives a `TupleContext`. Reconstruction still
  works when the right exterior is empty. A temporary literal used
  in the proof is cancelled before obtaining the context.
- `actual_short_exterior` locates the hole in the successful tree
  witnessing ordinary rule thickness. Its exterior cost is at
  most that tree's length, and it accepts every yield of the label.
- `internalPattern_realizes` reconstructs the actual positive
  fillings for all slots in the specified order and type; its
  length is exterior length plus fan-out. Theorem 2.4 then yields
  `short_internal_classes`, with the same type and full tuple
  distribution and a uniform polynomial depending only on the fixed
  observer and fan-out. `short_root_types` uses the single root slot
  directly and certifies a short word of every realized positive
  sentence type.
- No theorem about general learning operators or update costs is
  claimed by this checkpoint. No manuscript, PDF, or vendored P11
  sources were changed.
