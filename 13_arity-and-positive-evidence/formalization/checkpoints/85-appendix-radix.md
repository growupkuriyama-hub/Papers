# Checkpoint 85: radix lower bound for independent tests

Target: provisional-final Paper 13 at `eba36a2d71f91c1d87789194d2d67562c5e8165f`.

- Corollary A.7: instantiate every positive integer doubling depth and
  every chain of at least two elements. The level grammar is exact:
  at a given weight either the word is its single top letter or all
  letters divide the next smaller weight and partition into radix-many
  aligned blocks. The proof builds native parses in both directions.
- Fill all siblings of the marked derivation with one-letter
  shortcuts. The designated level contributes at most one radix;
  above it each descent charges at most the radix minus one.
  Every rule, including intermediate binary doublings and their
  stage-zero aliases, is covered by this witness bound.
- The passing language for the independent Boolean test is exactly
  the pure word. With the manuscript's parameters `d,n`, length
  is `2^(d*n)`, marked thickness is at most `d*2^n`, and
  presentation size is at most `13*d*n`. Every fixed degree below
  `d` fails even with a typing-dependent polynomial in size.
- Next: Appendix B's ordered sliding products on short and long
  words, followed by the Rees-coordinate and local-group bridge.
  No manuscript or vendored Paper 11 sources changed.
