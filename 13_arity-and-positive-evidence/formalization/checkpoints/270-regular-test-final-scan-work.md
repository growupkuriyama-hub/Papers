# 270 — Metered labelled scan for regular tests

Lean 4.19 checks an executable counter-only scan and its agreement with
the final decision scan from checkpoint 269. Its indexed-operation charge
is at most 1 + |roots| (7 + 6 |alphabet|): each root is visited at most
once, each selected root scans the alphabet once, and success short
circuits the remaining roots. No filtered label list is allocated by
the metered scan. This is a bound only after graph marks and SCC IDs
are available via indexed tables, not a total DFA decision bound or a
wall-clock claim about arbitrary Lean function inputs.

Warning-as-error and the three named axiom audits passed (no sorryAx).
The smoke tests check exact charges for successful short-circuit and
negative scans. The new pending piece remains construction and verification
of root reachability, both square reverse searches, and the SCC tables.
