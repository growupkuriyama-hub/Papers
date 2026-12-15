# 276 — Thickness accounting for private rules of the fixed-cap transform

For a derivation trace in which each old rule emits its distinct core rule
and every privately owned unary adapter exactly once, the new count for
a valid (old rule, adapter index) is the old rule's number of uses.
Nonexistent tags count zero, and distinct owners cannot contribute to
the same tag. Consequently the maximum use count does not increase
under this trace correspondence. The rank bound is max(1,r), not r
when a rank-zero rule is expanded by unary chains.

Lean 4.19 warning-as-error and three named axiom audits passed, with no
sorryAx. Smoke tests distinguish two uses of a rule with four private
adapters from one use of a rule with two. Remaining: prove that actual
grammar derivations and their decoded traces satisfy this correspondence,
that the rewritten presentation has linear size, and finish the fixed-cap
learning transfer. This file proves the accounting, not the grammar map.
