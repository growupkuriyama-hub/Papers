# Real blank start to populated graph-parameter columns

One fixed binary program discovers the input length, allocates a
row-major register bank, repositions both heads, and reads the
unary header fields. No preformatted work tape or supplied width
is required. The length remains in column zero.

- `position_first_exit` uses a bounded input rewind and a fixed
  number of work moves to align with the first payload row, even when
  there are no payload rows.
- `boot_header_first_exit` and `compiled_blank_header`: each
  designated column has exactly the sum of its input fields.
  Capacity follows from disjoint field spans within the real input;
  there is no extra arithmetic non-wrap assumption.
- The physical head index is at most 2*maxIndex(W+1,r)+1, where
  W is the binary input-length width and r is a fixed layout
  constant. This covers bank allocation, both handoffs, and decoding.
- Tests cover blank-to-parameters, repeated destination and empty
  field, plus the empty input with no fields.

Next: specialize to a concrete graph word and use the physical input
head at the first matrix data bit as the base of a relative query.
This avoids adding the header length to each first query address.
The complete encoded graph validator and counting machine are still
separate. Manuscript and PDFs are unchanged.
