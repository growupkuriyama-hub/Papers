# Two interleaved registers on the fixed binary work tape

The work tape contains little-endian rows (source bit, destination bit),
between two delimiters. The finite table reads the two bits of each row
in order, updates only the second column, and rewinds after reaching the
right delimiter. No width, value or random-access index is supplied to
the table. It does not move the input head.

- `copy_right`, `compare_flag`, `compare_preserves`: copy replaces the
  destination with the source; compare retains both registers and
  returns an accumulated mismatch flag.
- `add_value`, `subtract_value`: destination addition and destination
  minus source (also with incoming carry or borrow), with exact
  modular arithmetic identities and final flag. `subtract_borrow_iff`
  makes the outgoing borrow an unsigned ordering test.
- `compiled_register`: a width-W operation takes exactly 16W+8 binary
  steps, including the rewind; the all-prefix physical space bound
  covers even the unaligned compiler phases. Source column and both
  delimiters are preserved, as are all cells outside the payload.
- The new concrete binary replay tests cover nonzero heads, sentinels
  outside the payload, both comparison outcomes, carry and borrow,
  zero width, and malformed-row rejection.

Outstanding: initialize the register layout starting with an empty
tape; connect the interleaved layout to indexed input access; then
compile the complete graph-access and inductive-counting controller.
This is not a proof of class-level NL = coNL. Manuscripts and PDFs
are unchanged.
