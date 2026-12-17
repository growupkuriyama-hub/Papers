# Exact physical countdown walk from a prepared bank

Only Paper 11 formalization files are changed.

`compiled_walk_iff` proves a bounded accepting literal binary-tape trace exists exactly when the indexed at-most-fuel walk exists. The graph word explicitly encodes the reflexive arcs. The proof uses induction on the numeric counter, verifies both directions for arbitrary choices and certifies the retained zero/count/target/current values, scratch frame, and exact work bound via the command traces. On exhaustion the machine compares the current and target vertices. A theorem-level smoke proves acceptance of a concrete reachable target and rejection for every physical choice word when the arc is absent.

Scope: the bank is prepared and the work-space constraint holds along accepting witnesses. This is not blank-start initialization, a rank proof for time on all failed branches, the survey/census/layer controller, or the implicit configuration-graph evaluator. Next extend the one-step cost through the countdown induction and connect the blank-input header and existing indexed survey.
