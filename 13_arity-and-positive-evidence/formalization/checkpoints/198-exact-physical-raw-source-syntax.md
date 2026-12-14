# Checkpoint 198: exact physical syntax of the raw source

An arbitrary actual first exit of the blank-start four-field loader
needs four distinct zero positions. The proof inverts the linked
program, fixes the allocator's return bank, and extracts the separator
of the fourth field. The remaining three fields can return only by
finding three separate zeros strictly to its left.

`blank_source_returns_iff_parses` now gives exact syntactic success
on arbitrary raw input, not merely the prior forward witness. Tests
show nonreturn for three zeros and return for four, including a unary
field containing a true bit. This is exact first-exit behavior, not
yet physical rejection or a totalized standard source reduction.
Numeric header gates and transition-cell validation remain.
