# 290 — Whole-rule replay by native one-letter chains

The consistent decorated child tuples of checkpoint 289 are now realized
by concrete finite chains of the native single-letter unary rules. A
chain edits each component independently, previously edited components
are copied, and the head chain restores exactly the suffixes of the
variable-free core rows. The assembled core evaluation between these
chains equals the full original output tuple for every input assignment.

Lean 4.19 warning-as-error, a concrete multi-component edit order test, and
three named axiom checks passed without sorryAx. Remaining:
materialize private grammar labels and their chain routes, show actual
old/new tree replay in both directions, establish global size and usage
bounds, and instantiate the fixed-cap witnesses/time bound.
