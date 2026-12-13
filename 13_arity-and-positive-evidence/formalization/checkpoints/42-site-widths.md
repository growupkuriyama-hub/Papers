# 42. Finding and comparing wide branches

Part of Lemma 5.5 in the pinned Paper 13 manuscript.

- `wideForks` enumerates the actual wide binary nodes in preorder.
  Each entry stores the reachable context into the unmodified tree.
  The length of this list is the independently defined wide-fork
  count. Unit chains add no entries.
- `short_pieces_of_fork_count` and `forest_width_lt` prove the exact
  threshold estimate. `interval_wide_fork_count` uses the vendored
  real interval cover with at most 2h+1 roots and returns the original
  context of every tile. This produces the paper’s wide-fork count
  for the interior without assuming the pieces come from new trees.
- `wideForks_pairwise` shows each successive entry is either to the
  right of its predecessor or inside a strictly wider branching
  ancestor. An equal-width sublist is already disjoint and in word
  order, with no additional sorting assumption.
- `drop_whole_periods` deletes a whole number of periods at any
  offset, not merely a copy boundary. The donor slice agrees at the
  original offset when the start phase is the same.
- `cut_width_eq` takes two actual reaching contexts for the same
  nonterminal and shows equal width if the two boundary phases
  agree. A smaller donor would delete a positive multiple of the
  period, producing a second positive power accepted by the same
  exterior. This uses Lemma 5.3, not Paper 11’s typed-shortestness
  assumption. The argument does not require independent tests to
  pass on the grafted word.

Regressions use a four-leaf parse with a unit chain, two distinct
thresholds, and deletion beginning halfway through a copy.

Next: lift each tile’s wide-node list to the whole parse, keeping
its actual offsets and order. Group by label plus both phases;
inside a group use the checked width equality. Retain alternate
nodes to reserve a gap, round to copy boundaries, and add one
unchanged copy at each end. Finish the site count and simultaneous
replacement statement and then apply Lemma 5.4 in the image descent.
