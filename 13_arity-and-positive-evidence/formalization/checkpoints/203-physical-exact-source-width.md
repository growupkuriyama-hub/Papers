# Checkpoint 203: exact physical source width gate

The actual prepared source machine now computes
`max 1 (bitlength (n-1))` for positive state count. It decrements a
scratch copy, measures its bit length, and invokes a physical zero
test that copies one into the result only when needed. Thus the
one-state source really yields width one, not zero. A reentrant
equality comparison admits the continuation exactly when the
original width equals that computed value. It then restores the
five numeric scratch columns used by the subsequent cell sweep.

This exact equality is strictly different from the target parser's
admissible width interval. The smoke test invokes the physical
width computation on the actual blank-start header of a one-state
source. End-to-end raw routing and the malformed-source write-only
fallback are still separate. No manuscript or PDF changes.
