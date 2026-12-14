# Checkpoint 116: complete prepared virtual-edge oracle

Proof baseline: `eba36a2d71f91c1d87789194d2d67562c5e8165f`.

- One fixed physical program now decides any diagnostic virtual
  edge, including start and accept codes, from the two numeric
  ordinals on a prepared bank. It runs only the selected leaf,
  writes the exact edge bit, restores both heads, and preserves
  every caller column outside the explicit scratch footprint.
- The one-letter and alphabet-scan routines read the
  original dense transition table. Its checked trace compiles to
  actual binary work-tape steps, with an all-prefix space bound
  and a polynomial debit depending only on numeric dimensions.
  A common affine function of the logarithmic input-size envelope
  suffices for every ordinal and table address.
- A deterministic physical call can run inside an arbitrary
  binary-choice controller without changing its first exit.
  Separately, `membership_step_only_one` proves that each existing
  abstract counting step selects at most one raw edge, then
  computes its continuation using only that answer. No adjacency
  row or matrix is materialized.
- Blank layout initialization and the actual outer counting
  controller remain open. In particular, the prepared state,
  table dimensions, and width hypotheses should not be confused
  with a whole standard-machine acceptance proof.

Verification: standalone build and all 1,641 axiom inspections
passed, including the complete edge and counting-request bridge.
The parent checkpoint's 116 regression outcomes are carried
forward; the affected umbrella and query tests and new complete
raw-edge smoke are replayed for this checkpoint. No warnings
or placeholders.
