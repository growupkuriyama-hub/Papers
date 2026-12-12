# A fixed bank of arbitrarily many zeroed columns

Iterating the verified row-stride table r times initializes 2^r
columns, with r chosen independently of the input. Column zero stores
the input length n, all other columns store zero. There is no setup
assumption on the work tape; the physical program starts blank.

- `observe` identifies the exact contents of each column of each row.
  Re-padding an already zero scratch cell leaves it zero; each boundary
  row consists of consecutive delimiters.
- `compiled_bank_power` supplies a bounded physical trace with
  exact width W (the bit length of n, or zero for the empty input).
  By `maxIndex_cells`, the all-prefix bound is 2*2^r*(W+2)
  physical cells. Time is at most 4^(r+1)*(n*(2W+4)+3) steps.
  The input head ends at the right marker, and work head at cell zero.
- Physical replays exercise one, two, four, and eight columns and
  explicitly reject an inadequate-width check. To avoid interpreter
  stack growth in these finite regressions, the checked tape prefix
  is periodically materialized without changing the transition table.

## Next proof interface

Join the bank initializer to its caller only at the aligned exit:
`encodeN (Length.live 6 ...)`. This needs a first-exit transport
through the nested row packets; none of the three intermediate
phases has an aligned stage. Do not assume the standalone widened
exit is stationary after one step (it is stationary after a packet).
The left delimiter for a caller is at virtual column 2^r-1; first
data row starts at 2^r. For an ALU over the larger bank, one row
can be cached in finite control because the number of columns is
fixed; then write only the chosen destination and move to the next
row. Use multiple columns per large ordinal if a single bit-length-n
column is insufficient.

The input graph lookup and the end-to-end binary counting verifier
are still open. No claim of a complete class-level NL = coNL proof.
Manuscripts and PDFs are unchanged.
