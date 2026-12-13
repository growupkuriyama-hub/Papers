# 48. The actual common short word inside a branching site

Only Paper 13's Lean formalization was changed.

- Width rigidity and site selection now take the actual reaching
  context of a non-initial source subtree. A graft contradiction
  uses this same accepting exterior in both derivations. The counting
  height is still that of the original subtree, not of the whole tree.
- GuardedFrame.inner_grid puts B whole aligned copies strictly
  inside an original wide branch. ParseContext.inner_graft and
  ParseChange.restrict_to_context show that all original grafts on
  this interval genuinely lie in that branch, and that subtracting
  the original start preserves the changed factor exactly.
- GuardedFrame.short_word grafts the changed interval into the
  selected node, shortens its two flanks in place, and leaves the
  outer fragments and guard copies untouched. The result z has
  length at most budget + 2 H0 + 4b. Its type is fixed on both
  sides by the idempotent type of A, and its image rank is no
  larger than that of the actual middle change.

Next: use the checked construction in the count contradiction
(WindowDrop), then take the attained maximum of the attained
minimum rank over each level of aligned windows. Finish the
strict descent and the exact finite form of Lemma 5.6; continue
with 5.7 and 5.8. No paper-wide verification claim.
