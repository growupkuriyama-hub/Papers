# Blank-to-length initialization on the binary work tape

A single fixed table starts with both heads at the left and the physical
work tape all zero. It writes two delimiters, counts exactly one per
data symbol, and leaves the input head at the right end and the work
head at the left delimiter. Overflow grows the payload by one high bit
and writes the new delimiter on a fresh blank cell; all cells beyond
it remain blank.

- `grow_replay` proves one increment, including a concrete bounded
  trace through every phase of overflow and rewind.
- `compiled_input_length` starts at the actual binary initial
  configuration. For n<2^W, it visits only physical indices through
  2W+3 and takes at most 4(n(2W+4)+3) steps.
- `compiled_length_logarithmic` chooses W=0 for n=0 and
  W=floor(log2 n)+1 otherwise. The output width is exact (not just a
  padded upper bound), and the specification is independent of the
  data bits. The runtime carries no copy of W or n in finite control.
- Physical replay checks empty input, rollover up to new high bits,
  different data patterns, and a deliberately insufficient space
  bound; the latter does not pass.

This initializes **one** contiguous register, not the full collection
of counters used by the ordered counting controller. Multi-register
reservation, graph lookup and the end-to-end verifier still remain.
The manuscript and PDFs are unchanged.
