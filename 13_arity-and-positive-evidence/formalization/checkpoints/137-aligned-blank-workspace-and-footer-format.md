# Checkpoint 137: aligned blank-start workspace and dimension format

Current manuscript: stage 4, `606e14b5`. Scope: Proposition 9.2,
physical work-tape initialization and input representation. No
manuscript or PDF files changed.

## Checked physically

- After the variable-width loop, `unfence_first` writes exactly
  one zero payload symbol in place of the temporary fence. It
  reconstructs the ordinary row list with its all-zero high
  suffix and rewinds to the genuine left delimiter.
- `erase_column_first` uses the existing bank copy at the
  actual input-head position. The zero source is certified;
  copying it clears the tag column and alters no other column.
- `blank_workspace_first` composes the entire prefix from the
  blank tape. For the constants 22 and 8, the returned bank has
  exactly `9 * Length.width N + 22` rows, holds the input length
  N in column zero and zero in every other column, has two real
  separators, and leaves the work head aligned at the left
  delimiter. It leaves the input head at the right end. Every
  workspace prefix is bounded.

## Checked as an input specification

The proposed ordinary binary input is the literal table
payload followed by three fields `0 1^n 0 1^m 0 1^w`. Read them
backwards, so the first three zeroes terminate the metadata
without interpreting any table bits. `decode_table_footer_iff`
verifies exact validation and inverse uniqueness, including
payload size `n*(m*w)`, positive dimensions and enough bits to
encode states. This is the functional specification only, not
yet the physical input reader.

Next: connect a finite-control left-reading unary field scan to
three actual incremented bank counters. Prove the dimension
reader and arithmetic initialization of `initialColumn`. Then
verify the table payload read under the input suffix (absolute
addresses remain unchanged, but the physical right end is later)
and compose with the existing prepared verifier.
