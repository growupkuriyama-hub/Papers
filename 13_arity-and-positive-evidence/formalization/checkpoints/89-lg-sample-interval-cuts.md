# Checkpoint 89: exact local-group sample constant and interval cuts

Target: provisional-final Paper 13 at `eba36a2d71f91c1d87789194d2d67562c5e8165f`.

- A.5 is complete. Transport the chosen original short context
  through typing and pruning, pick genuinely shortest typed
  representatives and use a separate hole context at each start.
  The positive sample built from those names and filled rules is
  characteristic and satisfies the printed quadratic size estimate.
  The exact BUNF thickness estimate is separately certified.
- Lemma 2.2 in progress: each interval partition is represented
  by exactly the expected bit budget. The executable scan merges only
  truly adjacent child positions, preserves literal expansion, makes
  no empty output row, and numbers the emitted runs in child order.
  Start from these kernels for native rule simulation and grammar-level
  sizing and thickness. No manuscript/vendored source changed.
