# Exact four-symbol-to-binary work-tape compilation

A source program has two Boolean tracks, the same read-only input,
and the same head-movement rules. Its blank symbol is (false,false),
so the initial encodings are exactly the original all-zero tapes.
The compiler constructs a computable finite ordinal instruction table
from the fixed source table. One source step is simulated by four
binary steps: read bit one, read and write bit two, write bit one and
take the first half-move, take the second half-move. Only the second
physical label supplies the nondeterministic source choice. Halts before
the packet ends are absorbing.

- `four_steps` checks the local round-trip on arbitrary configurations,
  including invalid head moves.
- `compile_accepts_iff` extracts a source witness even from arbitrary
  binary choice words. An accepting partial final packet can be padded
  because acceptance is absorbing.
- `bounded_compile_accepts_iff` gives an exact bounded correspondence:
  k+1 virtual work cells are simulated by 2*(k+1) binary cells. The prefix
  bound covers the unaligned phases, not only the packet endpoints.
- The smoke test checks mixed writes, opposite head moves, active input
  reading, arbitrary padding choices and a one-bit-too-short tape.

This does not yet implement the indexed counting controller in the
four-symbol source model. It establishes the fixed-program compilation
and the exact constant factor for that work-tape alphabet. No paper source
or PDF was modified.
