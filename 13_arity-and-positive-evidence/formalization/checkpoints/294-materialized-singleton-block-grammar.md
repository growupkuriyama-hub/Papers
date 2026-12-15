# 294 — Materialized singleton-block grammar and forward replay

The private-label space now carries the actual finite rule catalogue:
one transformed core tag per original rule and one rank-one tag per
letter edit on the child and head chains. Lean proves the finite rule
table exact, goodness of every resulting rule, and rank at most
max(1,r). For each old rule, both private routes and the core's
membership are proved in this actual compiled grammar, not assumed.
Every old native derivation embeds with the same output tuple.

Lean 4.19 warning-as-error and four named axiom checks passed with no
sorryAx. Still open: reverse decoding from actual compiled parse
trees (including the direct-to-old-head case), global linear size and
rule-thickness bounds, and the fixed-cap final witness and work theorem.
