# Local-period proof: long lots and compact interchange records

- `CFGIntervalLots.lean` connects each frontier slot to its actual
  reaching context in the original parse, with exact position.
  A lot with more than ((2h+1)J) letters contains a subtree with
  length in ((J,2J]), including unit rules. The proof first uses
  the arbitrary-cut cover, then descends in the actual parse to a
  minimal sufficiently long subtree. This is the long-lot step,
  not yet the grouped identical-word replacement argument.
- `LocalPeriodCutTags.lean` proves compact exchange on real
  derivations. A cut records either its exterior offset, the
  index/offset of a partially cut code, or a single boundary marker.
  When both tags and the nonterminal agree, swapping the two
  subderivations changes exactly the wholly enclosed codes. Absolute
  cut positions need not agree; nor does one need to distinguish
  boundary ordinals for the exchange. Code identity is still used
  for a partial code, even when two literal codewords coincide.
- With (m) possible code indices, a common exterior bound (E)
  (strict on the right) and code-length bound (C), the bounded tags
  have exactly (1+E+mC) possibilities each. The artifact includes
  both the cardinality calculation and the faithful bounded-tag
  encoding of actual cuts. Smokes exchange cuts at different
  positions and distinguish boundary tags from clipped codes.

Next: use the short common replacement in grouped lots, prove the
short-code construction with its witness contexts and subset-sum
selection, and connect the compact records to
`Interchange.record_count` with balance (t-1) among (3t) codes.
The numerical final step should bound the weighted binomial peak at
(j=t); do not reuse the older quarter-balanced exponential bound.
These steps, rather than the literal exchange or two-cut operation,
remain necessary for the full revised Lemma 5.3 and degree 30.
