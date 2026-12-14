# Checkpoint 91: charged native membership from an explicit rule roster

Target: the provisional-final Paper 13 at `eba36a2d71f91c1d87789194d2d67562c5e8165f`.

An explicitly numbered grammar is queried without enumerating the
whole chart space merely to obtain fuel. The executable fuel is the
label count times `(query length + 1)^(2*fan-out)`. A duplicate-free
roster of the original grammar rules is the input format, rather than
a pre-expanded table of chart rules.

1. Enumerate endpoint pairs, original substrings and positive pieces.
   Enumerate all dependent input tuples; spell rows to test whether
   they are substrings, with per-letter equality. Accepted instances
   cache their rows before subsequent comparisons.
2. Deduplicate the resulting clauses with a measured comparison of
   whole lists of input marks, charging for component cells and
   letters. Clause and mark comparisons have exact equality specs.
3. Saturate the list using exactly the old kernel's rules. Use a
   soundness/completeness proof with explicit clock, and optionally
   answer the empty word using the independent empty-word bit.

`queryWithEmpty_correct` is an equivalence to the language with the
independent empty bit. `queryWithEmpty_meter` bounds the debit by
explicit formulas polynomial in the grammar size and query length
for constant fan-out and rank. This is a list/letter and indexed-label
work model, not Lean VM time or a bit-cost benchmark. Passing a
structure with composite word-valued labels directly would require
charging that comparator or numbering the labels first.

The ordinary/reduced whole prefix-update compiler and inclusion
algorithm still need aggregate construction-time proofs. In particular,
this checkpoint does not treat construction of their roster, names,
or normalized prefix entries as free.

Scope: formalization only. Paper 11 and its local snapshot are unchanged.
