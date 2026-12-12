# Reusable physical walk step with exact row-register update

Base: main after PR #412. Only Paper 11 formalization files are changed.

`TwoTrackArcAdvance` composes an exact selected arc return with a physical copy of the saved destination into the row register. It returns at the left delimiter, one step from re-entering the same command. `advance_from_arc` realizes every actual edge, and `advance_exact` extracts an actual neighbour and the updated current register from every successful first return. The bank width, exterior, and other live columns are preserved.

`indexed_advance_iff` makes this the exact `HasArc (graphDelta A)` step when the explicit input is the reflexivized graph word `graphInput (graphArc A)`. No synthetic identity edges are assumed in an unmodified input word.

The physical smoke executes two advances in succession (0→1→0), including cases rejecting a missing second edge and a wrong first choice. This is a finite regression, not a proof of a variable-length walk.

Next: allocate a remaining-length counter (a distinct available column), decrement on every successful step, compare the final current vertex with the retained target, and prove the full bounded walk iff by induction; reuse `CommandLoop.Refines` and scope both acceptance and arbitrary failure branches. Then compile survey/count/layer using the indexed program and connect the genuine blank-tape initializer. An implicit configuration-edge evaluator on the original input is still a separate major step. The independent NL = coNL formalization is not complete.
