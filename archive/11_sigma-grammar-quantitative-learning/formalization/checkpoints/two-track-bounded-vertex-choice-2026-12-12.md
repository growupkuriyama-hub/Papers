# Exact bounded nondeterministic vertex selection

Base: main after PR #404. Formalization only.

`TwoTrackVertexGuess` links the nondeterministic register write to the physical strict range test. A one-step adapter advances from the left delimiter to the first payload cell. There is a dedicated rejecting continuation on failed tests, distinct from the caller.

- `compiled_vertex_guess_iff` proves exact bounded acceptance from any aligned, correctly formed bank for every physical choice word. No unchecked candidate can reach the caller.
- `canonical_guess` shows why ignored nondeterministic choices never appear in the postcondition: on registers of equal width, the numeric value determines every bit.
- `compiled_vertex_index_iff` characterizes the interface by a genuine `Fin N` vertex, including the empty case, with all noncandidate/nonscratch columns and exterior cells preserved. The caller is entered at the first payload cell, with its input head unchanged.
- Executed regressions distinguish the valid boundary candidate, equality and larger candidates, empty range, a wrong expected legal vertex, and the caller's own nondeterministic branch.

Next: the existing explicit graph lookup and this exact vertex selector are ready to hook into a re-entrant command dispatcher. There is still no physical implementation of the entire counting loop, nor of querying the implicit configuration graph from the original input. Do not conflate this checkpoint with the completed 17 paper-specific results or with a completed independent NL = coNL proof.
