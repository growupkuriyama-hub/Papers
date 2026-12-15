# 288 — Exact buffer plan for a native singleton-block row

The executable buffer plan lists one (variable occurrence, prefix,
suffix) triple for every actual slot, in its original order. Lean
verifies the critical value equation: if the child tuple components
carry these prefixes and suffixes, the transformed core spells the
original row, with only a separate head suffix needed in the
variable-free case. In particular both child buffers can be attached
to the same variable, and a literal-only row has no child to edit.

The statement uses actual `spell` on native rule rows, not a parallel
notion of evaluation. Warning-as-error, two explicit buffer regressions
and named axiom checks passed without sorryAx. Next: combine the row
plans via the rule's noncopying invariant, realize each child's tuple
by the checked private unary chains, then lift and decode derivations.
