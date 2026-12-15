# 286 — Core row normalization for actual native rule templates

The actual native row is losslessly split into its literal runs and
variable occurrences. Lean aligns the sequence of blocks just before
the slots with the earlier verified adapter replay and proves exact
recovery of the native spelling. The executable core keeps the first
letter before a slot and the final letter of a trailing run. A
variable-free row retains its first letter instead. Every core has
only singleton terminal blocks and the same variable sequence.

The resulting core is an actual positive linear nondeleting MCFG
template with the same input/output arities. It preserves child order.
The remaining grammar-level work includes non-adjacency preservation,
exact placement of the unary chains for an entire rule and global
decode/replay with private labels and quantitative overhead.

Lean 4.19 warning-as-error, two explicit retained-letter tests and
three named axiom checks passed with no sorryAx.
