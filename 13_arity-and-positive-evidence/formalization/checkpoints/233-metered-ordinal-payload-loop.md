# Checkpoint 233: a resource-bounded physical streaming-loop contract

`metered_ordinal_payload` composes verified one-bit first-return
calls without unfolding the compiled control sizes. The emitted tape
history is not represented in the work state. From cursor `start`,
with exactly `count+1` ordinals remaining and per-call debit at most
B, the loop emits the indexed bits in order and has debit plus one
at most `(count+1)*(B+1)`. The final stable tape invariant is for
the exact end ordinal, and the whole first-exit call uses the
original space cap.

This is a parametric theorem, not a claim that the actual graph
writer has yet been composed. It leaves the exact, uniformly metered
one-bit continuation (including increment and the end test) to be
instantiated. The unchecked graph-specific draft is preserved on
`13/lean-graph-writer-draft-dec14`.
