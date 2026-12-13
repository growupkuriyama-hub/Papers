# 46. Actual window changes and two exchange hypotheses

Only Paper 13's Lean formalization was changed.

- `ParseChange` records actual same-label grafts in a given source
  parse with their original contexts and disjoint source offsets.
  The edit list may be empty. Compiling the marks gives a real
  derivation. Changes in adjacent source intervals compose.
- `factor_mem_shared` splits the literal edited factor from the
  unchanged exterior. Thus two different changes in the same
  source interval share a real accepting context. Ordinary covers
  make an interval factor of length at most (2h+1)T.
- `WindowChange.exists_min_rank` picks an actual attained minimum
  image rank among short changes on nonempty subintervals of a
  specified original window, not among unrelated words.
- `simple_short_context` removes repeated nonterminals from a
  shortest reaching path, then chooses short ordinary siblings.
  `short_outer_context` grafts that path onto the original subtree
  after independently shortening both exteriors of the middle
  change. The precise cost is 2H₀+N*T, in terms of the height of
  the original subtree, even if the middle replacement grows.
- `unchanged_aligned_power`, `GuardedFrame.changeAt_factor` and
  `short_context_before_guarded` identify the exact old copies
  before a single guarded graft. `exchange_ac` checks that the
  sites in the final U of 3U copies have span ≤U, so the period
  cutoff supplies (a), and the 2D old copies plus the changed site
  have an actual accepting context satisfying (c).

Next: form successive gap changes between the actual padded
sites and identify the literal factors of all subdisplays. This
will supply the common accepting contexts in (b). For constant
image size, produce the common short word z with its inner
minimum-rank change and unchanged boundary copies. A short
window strictly inside the selected branching node may only
use nodes within it: an ancestor of the selected node is too
wide and a disjoint subtree cannot meet the window. That
restriction of an actual change to the selected node must be
checked, not presumed. Then bound the display budget, use the
window minimum for every prefix, and prove strict descent.
