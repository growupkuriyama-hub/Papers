# Arbitrary-cut local period: exact exchange interfaces

Partial audit of Lemma 5.3 / Appendix C of Paper 11 as revised at
`299f392633dfec76888b14371a08b14ca547eb1c`. Builds on the
[simultaneous-returns audit](two-track-bit-and-local-period-audit-2026-12-13.md).

- `LocalPeriod.power_test_of_positive_context`: from two
  positive powers followed by a shared suffix in the same accepting
  context, an idempotent type yields the distributional period
  (A\equiv A^{1+j-i}). It uses only positive-word substitutability:
  the common prefix power and suffix are moved into the actual
  witnessing context, not cancelled in the typing.
- `LocalPeriod.add_code` and `codes_have_total`:
  given the displayed commutation relations at each selected distance
  and the one collapse law, any nonempty list of codes evaluates
  up to word distribution to (A^{V-D}z), where (V) is the sum
  of code values. Neither universal commutation with (A) nor
  distinctness of codes is assumed.
- `BinaryCFG.Parse.markedCount_eq_countP` and
  `balanced_marked_subtree`: exact counts on half-open word intervals,
  and an actual subderivation in the same parse with between (t)
  and (2t) marks. It returns a genuine context and unchanged replay,
  records the correct global leaf offsets, and handles unit rules.
  Smoke checks cover nonzero offsets, out-of-range marks and descent.

Not yet proved: the arbitrary-cut short-replacement cover, grouped
independent alternatives and their shared contexts, the cut-record
swap of specifically the wholly enclosed codes (including both
junctions, boundaries and cuts inside a code), and the cardinality
argument. These are needed before deriving the new explicit bound
from the already checked conditional arithmetic. The next exact
step is to extract the replaceable frontier of an arbitrary
half-open interval in an actual positive binary parse. Separately,
the range-based count above can be instantiated with code starts.
