# Two-value conjunctive contexts: cost audit

This note distinguishes the machine-checked correctness of the search from
its implementation cost.  The declarations `P10.twoValueSearch_iff` and
`P10.relativeTwoValueDecidable` verify the search and its translation to
relative conjunction, for an arbitrary finite ranked signature and any
finite carrier.  The tests check both a positive (AND) and a negative (XOR)
example.  The argument below is a separate RAM-cost audit.
The later `P10.twoValueProfile_spec` verifies exact candidate recognition
and a polynomial bound for the metered core scans. The meter charges
one occupied-state read per round and a bounded coordinate cost per
transformation; it does not measure the Lean set implementation's runtime
or formally account for initialization and placement in indexed memory.

Assume an explicit operation table for each symbol, index carrier elements
by `0,...,q-1`, fix the signature, let `r` be its maximum arity, and set
`Q=max(2,q)`.  Use the fixed point in `P10.mem_finiteGround` to compute
ground values.  There are at most `q` passes over at most
`O_sig(Q^r)` operation-array entries.  Index each set of ground values by a
bit array.  To obtain the generator templates, enumerate a symbol, a hole
position, and a vector of ground side values.  There are at most
`O_sig(Q^r)` templates.  One generator application consists of inserting
the value in the chosen position and performing a table look-up.  It is
constant work at fixed signature on an indexed RAM.

For a tuple of arity `k` (either 2 or 4), `P10.mem_finiteContextOrbit`
identifies the exact orbit, and `P10.inflationStage_fixed` gives a
`q^k`-round saturation limit.  There are at most `q^k` states per round.
A bit array indexed by the base-`q` tuple code implements membership and
insertion. Enumerating the states and all generator templates therefore
costs `O_sig(Q^(r+2k))` operations, allowing the intentionally inefficient
full scan in every round. A queue would avoid repeated scans but is not
needed for this upper bound. Use the same template list for all orbits.

For each of the at most `q^2` ordered pairs of distinct ground carrier
values, enumerate the split symbol, two distinct child positions, the
remaining side values (at most `O_sig(Q^r)` choices even if two dummy
positions are retained), and both translated pairs (at most `q^4`
choices). This yields `O_sig(Q^(r+6))` candidates; for each, check the two
pair memberships and the four-result membership. Recomputing even all
three orbits for every candidate costs `O_sig(Q^(2r+14))` overall.
The `q=0` and `q=1` cases have no distinct pair and are rejected directly.
This coarse bound is for a direct indexed implementation of the exact
search, not a claim about optimized complexity or the execution of Lean's
set library. The indices use `O_sig(log Q)` bits, so the corresponding
bit complexity remains polynomial.

Checkpoint 48 adds `indexedTwoValueCertified` for the actual indexed decision, with contiguous Boolean vectors, radix tuple addresses, finite recipe scans, and a bound including their preprocessing. In `meteredOrbitRounds_exact` the memory charge is derived from the number of attempted writes. Word operations (including index arithmetic, table reads and comparisons) are assumed unit cost at fixed signature, not costs measured on Lean's immutable vectors.

`meteredArraySearch_spec` now links the actual explicitly enumerated decision to the complete polynomial budget. `candidateList_length`, `moveProbeList_length`, and `meteredOrbitRounds_exact` justify charging candidate enumeration, preprocessing, and Boolean array accesses. The model assumes contiguous buffers and constant-work indexed word accesses (including comparison, division/multiplication for bounded-width radix arithmetic, and fixed-operation-table lookup). The work counter deliberately charges the full scan, including rejected templates and candidates; early exit does not increase it. Constants can absorb low-level details of the word operations. This verifies the stated RAM bound for independently implementing the loops, not the literal timing of Lean's persistent vector or list runtime. Smoke tests exercise both acceptance and rejection with the explicit lists and arrays.
