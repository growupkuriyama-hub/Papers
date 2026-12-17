# Exact target and edge tests and a persistent flag on the census bank

Base: PR #426. Only Paper 11 formalization changes.

The shared exact arithmetic interface exposes the surviving bank, finite-control flag, and head position for every bounded replay and arbitrary first return. The target predicate compares the selected ordinal and queried ordinal without changing any column. Both target equality and literal-matrix adjacency now expose the same caller-facing flag convention, preserve all odd registers, and return at the odd left delimiter. The broad graph predicate uses the reflexive input encoding, not an oracle over configurations.

The persistent "found" write subtracts the flag column from itself with incoming borrow one. The result is the all-ones column, independent of the preceding value, with no writes to other columns. Thus nonzero indicates that a match has occurred, and repeating the write is safe. Smokes check equal and unequal ordinals, setting the flag from zero and from all ones, and both flag values in both query modes.

Next: physically compose the verified inclusion (walk and increment) with the normalized query and conditional found write, then refine the ordinal-loop theorem to preserve the survey's OR flag. Use the exact prior count for each round and finally connect the blank start and the implicit input evaluator. These are checked subroutines, not a complete complement verifier.
