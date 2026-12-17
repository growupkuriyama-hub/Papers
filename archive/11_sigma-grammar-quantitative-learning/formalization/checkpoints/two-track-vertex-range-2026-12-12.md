# Exact physical call and strict vertex-range check

This checkpoint follows PR #403 and changes only the Paper 11 formalization.

- `TwoTrackGuessCall.compiled_guess_call_iff` (namespace `Guess`) connects guessing to an arbitrary nondeterministic caller. It handles both directions for all bounded physical choices, including paths stopped inside four-step packets. Uniqueness of the tape matching the output rows and retained exterior avoids any existential mismatch.
- `TwoTrackVertexRange.vertex_range_first_exit` (namespace `Wide`) implements copy-to-scratch followed by subtraction, and returns on two different control states. The smaller-than test is strict: equality does not pass. Reads and writes use the allocated work bank. If scratch is distinct from both operands, it preserves the candidate and graph size. It has a (2(4CW+3)) virtual-step bound and no prefix outside the existing bank.
- `compiled_vertex_range_call_iff` transfers the exact Boolean result to a nondeterministic physical caller. Regression tests cover less, equal, greater, zero, and an ignored choice that must still be delivered to the caller.

Next: combine guess and range into one reusable control operation with a failure state, then connect it and the checked graph lookup to the counting loop. The implicit configuration-graph input later needs its own implementation rather than a materialized adjacency matrix.
