# Vertex selection as a re-entrant command

Base: main after PR #407. Only Paper 11 formalization files are changed.

`TwoTrackVertexReturn` packages physical register guessing, head repositioning and strict range checking as one command with two first-exit labels. On a true return the candidate is exactly a member of `Fin N`; every member can be returned. On false, the controller must reject. No trace can accept inside the command. The correctness covers arbitrary finite first-exit traces, using the converse composition theorem. The input head, exterior and all other live columns survive.

The witness bound is `10*(C*W)+11` virtual steps with all work-head prefixes inside the prepared bank; one virtual step compiles to four binary steps. The new finite smoke calls the same command twice in succession on different destination columns using the verified dispatcher and tests both the empty-range and out-of-range failures.

Next: connect this command and graph lookup to the indexed walk verifier with explicit cost, then assemble survey and layer loops. The final connection to an implicit configuration-graph evaluator from the original input also remains open.
