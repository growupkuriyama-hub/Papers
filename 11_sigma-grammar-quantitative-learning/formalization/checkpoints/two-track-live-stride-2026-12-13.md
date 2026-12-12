# Live tape stride preserving a disjoint caller lane

Only Paper 11 formalization files change.

The previous stride was for initialization and overwrote padding. The new `PreservedStride.program` executes source code on the even lane and rewrites each touched odd cell with its original value. `two_steps` works for all pairs of choices; the second choice is unused. `first_pairs` and `first_inverse` preserve and extract genuine first exits, including exact packet lengths, one shared all-prefix work bound, and every cell of the auxiliary lane. `compiled_framed` proves eight actual binary instructions per source step.

`TwoTrackStrideBank` proves that the resulting tape is still an ordinary, arithmetically accessible double-column bank, with exact even/odd projections. The binary smoke exercises all three head directions, ignored choices, nonzero auxiliary data and a truncated packet.

Next lift the physical countdown walk as a success-only returning subroutine, and add survey registers to its independent caller lane. The walk's command-local proofs and prepared/blank-start reachability are available, but the census and implicit-configuration-graph execution are not yet complete.
