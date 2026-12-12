# Physical read-only input addressing

A fixed source program reuses one modular-decrement macro. A
non-underflow result advances the input head once and re-enters the
macro. Underflow performs no input-head motion and returns the
current input symbol in one of four control states, distinguishing
both end markers from the two binary data symbols. The compiled
routine uses literal binary-work-tape instructions and has no indexed
input lookup primitive.

- `compiled_seek`: from input position I and a preformatted W-bit
  scratch register holding V, the routine reads exactly at I+V and
  restores the work head to the left register delimiter. The witness
  length is at most 4(V+1)(2W+3) physical steps. No other register
  or delimiter is modified. The offset register is consumed.
- `compiled_seek_out_of_range`: overflow of the read-only input
  head rejects, unlike the valid right-end symbol.
- `compiled_absolute_seek`: a head-rewind prefix lands exactly at
  the left marker before applying relative seek, so a stored absolute
  address is independent of the caller's initial input-head location.
- Regressions execute the binary table at both end markers, both data
  symbols, a nonzero starting input position, an out-of-range offset,
  and the absolute seek from the right end.

Outstanding: a layout initializer with a uniform head-space proof;
register-to-register copying, comparisons and mixed-radix arithmetic;
the complete graph-access and counting-phase driver. This is not yet a
compilation of the inductive-counting verifier or class-level NL = coNL.
The paper and PDFs are unchanged.
