# 44. Exact guarded frames, replay, and the descent budget

- The padded site selection now retains the original two-copy
  margins. `WideFork.guarded` converts each chosen occurrence
  into its actual common-label frame, preserving start, width
  and both padded offsets.
- `GuardedFrame.single_spelling` proves that a single graft
  rewrites exactly the padded interval. The extra copy on
  each side is the original literal copy, certified by a
  periodic slice at an aligned coordinate.
- `select_guarded_frames` combines the numerical site count,
  the chosen common label, equal original widths and phases,
  and exact padded replacement equality with actual arbitrary
  subset replay on the same raw nodes. Its simultaneous replay
  preserves original gaps. The remaining literal interface is
  to identify all padded outputs in that simultaneous word at
  once, rather than only the exact single-graft spelling.
- `stop_at_image_count` verifies that a strict descent in an
  actual finite set of image sizes cannot last longer than
  its cardinality, and `local_period_of_strict_descent` gives
  the exact geometric-scale bound. `level_budget_contradiction`
  gives an explicit multiplier for the incompatible counts
  in a third of the larger window, using the paper's
  (E≤2P), (H≤P), and fixed upper budget for gamma.
  It does not establish a strict drop on actual grammar windows.

Regression: the raw middle leaf of a five-copy derivation is
grafted to a different letter, and the certified padded output
retains the two copy guards at the exact boundaries.

Next: use the same guarded frame group to obtain literal
simultaneous displays and bridge them to `DisplayWitness`.
Construct the short changes on the interior and the required
contexts using the actual covers, then prove the strict
image-size drop with `level_budget_contradiction`. Do not mark
the full one-hole completion theorem or the degree-eight result
as verified at this checkpoint.
