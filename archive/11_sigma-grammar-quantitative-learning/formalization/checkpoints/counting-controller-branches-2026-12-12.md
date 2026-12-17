# A polynomial all-branches bound for the finite controller

The rank in `CountingMachineTime` is defined for every layout and decreases
strictly at every live indexed transition. It composes along walks, surveys,
next-layer scans, layer updates, and the final survey. In particular, a bad
guess cannot hide a nonterminating branch behind the existence of some
accepting witness.

For an N-vertex graph checked up to depth D <= N, a live branch from the
initial configuration is bounded by

    D * (N * (N * (D + 2) + 2) + 2) + N * (D + 2) + 1.

Allowance for the final halt gives at most
N^4 + 2 N^3 + 3 N^2 + 4 N + 2 local choices.
At D = N - 1 this is a bound on a complete certificate for
nonreachability, with both soundness and completeness checked by
`ordinal_nonreach_iff_short_replay`.

The size bound is for a single branch of the nondeterministic indexed
controller. It is not a polynomial bound for deterministic enumeration of
all guesses, or a bound in physical work-tape head motions. At this point
the remaining standard-machine bridge is uniform compilation of its
indexed operations and read-only graph evaluator. This checkpoint
does not assert class-level NL = coNL.

Next: use a delimited binary encoding of fixed-count registers, first
formalizing increment/decrement, zero/equality, and reset-to-boundary
macros as actual work-tape execution. Then implement read-only
input indexing and the mixed-radix graph-edge evaluator, and compile the
controller's finitely many phases to a fixed instruction table. The
input-length initialization and the uniform space bound of the compiled
workspace must be checked, not assumed from the cardinality result.
