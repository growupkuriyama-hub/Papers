# 293 — Exact finite space of private labels

Defines private child stages indexed by owning counted rule, its
child position and the number of completed one-letter edits. The
initial child stage is the embedded old label. Private head stages
are indexed by owner and progress, with the final stage identified
with the embedded old head, so a zero-length head route requires
neither a fresh label nor an identity rule.

Lean verifies both endpoints' fan-outs and the exact label
cardinality: old labels plus the sum of child and head edit lengths.
Warnings-as-errors and the three named axiom checks passed with no
sorryAx. The finite rule set still needs to be materialized on this
label space, with its forward and reverse derivation proofs.
