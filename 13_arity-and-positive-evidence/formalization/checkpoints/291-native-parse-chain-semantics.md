# 291 — Real parse-tree segments for unary adapter routes

An adapter route through legal equally ranked fan-out labels is now
realized as an actual native MCFG tree, with the original input tree
at its bottom. Lean verifies both its evaluation (the checked tuple
replay, with fan-out casts) and exact additional node count: one for
each edit. This lets the subsequent finite-presentation construction
reuse the adapter semantics directly on derivations.

Warning-as-error and three named axiom audits passed with no sorryAx.
This result assumes legality of the route in the compiled grammar.
It does not yet show that every transformed parse follows such a route
or prove the full size and per-rule usage bounds.
