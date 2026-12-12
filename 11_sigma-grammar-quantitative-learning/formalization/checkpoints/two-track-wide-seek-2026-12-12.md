# Physical bank-addressed input access

A fixed finite table turns a column into a relative or absolute input
address. It subtracts a separate zero column with incoming borrow,
advancing the input head once on each successful decrement; the final
borrow observes the current symbol with no extra move. Absolute input
access has a verified input-only rewind before the lookup.

- `bank_first_exit` extracts the verified bounded first exit of a
  wide arithmetic command, including the carry/borrow/mismatch flag.
- `compiled_bank_seek` and `compiled_absolute_bank_seek` give the
  exact observation (either data bit or end marker). An address past
  the right end rejects on the physical machine. The scratch address
  column is consumed; all other columns, both markers, and outside
  cells are preserved. The physical work head stays in the bank at
  every prefix, including linkage and binary microphases.
- For C columns and W rows, a relative value V takes at most
  4(V+1)(4CW+3) physical steps. Absolute lookup additionally charges
  the input rewind and handoff. The represented V is naturally
  bounded by input length on an in-range request.
- Regressions cover both markers and data bits, arbitrary initial
  input positions, out-of-range rejection and neighboring columns.

Next: copy a live index to a scratch column, advance one virtual cell
from the macro's return point, and feed it to the absolute lookup
without losing the original index. Then derive actual graph table
addresses and compile the indexed counting driver. No manuscript or
PDF changes. The complete standard-machine proof remains open.
