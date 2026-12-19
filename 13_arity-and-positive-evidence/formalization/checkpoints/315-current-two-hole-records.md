# CP315 — Residue records and the two-hole bound

Input: `374890a45bf62d927f6c9732691754c9242321eb`; follows CP314. No
proof claims are credited solely from unchanged TeX.

The current Lemma 4.4 (`lem:equal`) needs equality of **total** saving
for equal records, not equal weights of each component or each run.
The native aligned resets in `records_for_unmarked_subtree` give
equality of the whole sentence lengths after reattaching the same
frame. `AlignedReset.same_weight` subtracts that unchanged frame to
recover equality of local subtree weights. `records_and_covers` also
treats the concrete position cover, with the extra inclusion and
span-mass hypotheses stated in Lean; those hypotheses are **not**
needed for the equality of lengths.

For the proof count, `unmarked_subtree_bound` encodes each integer
below the original subtree weight by (its preceding saving's record,
its offset below the next (T) positions). Record equality gives
equal material weights, and matching offsets give the same integer.
The resulting injection is the finite counting argument for
(n \\le T N_{\\mathrm{rec}}), with the code count for the actual fan-out.
`shortest_multi_completion_bound` composes the normal form, bounded
height and marked-node count with that local bound, including
adjacent observation slots. The Lean proof does not rely on a rank
cutoff fixed independently of the target grammar for this bound.

The four named checks in `Dec19TwoHoleBoundSmoke.lean` passed with
warnings as errors on the fresh Lean 4.19.0 checkout. They report only
`propext`, `Classical.choice`, and `Quot.sound`. This is the two-hole
local/length chain, not the independent observation classification,
the main evidence theorem, or the full regression suite. Continue
with the normalized grammar interface and the tuple-learning
transfer. No manuscript or PDF changes.
