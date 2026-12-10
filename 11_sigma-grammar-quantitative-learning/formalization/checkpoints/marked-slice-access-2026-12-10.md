# Marked slice access (Theorem 7.1)

Baseline: main 9c69835. Formalization only. No manuscript edits.

1. Verified: a context with separate left and right transducer runs
   lifts to a context at the exact product cell. A sibling that emits
   nothing becomes a unit edge with its actual intermediate state.
2. Verified: an aligned nonempty operand in any marked raw context
   yields a genuinely reachable trimmed slice label with two empty
   buffers, including when an exterior emits no tokens.
3. Verified: the suffix augmentation is one conservative grammar;
   it exposes the core at a designated child in the old context. The
   empty remainder uses a unit edge, and all productive old, slice,
   and literal labels have the stated ordinary thickness bound.
4. Next: connect this witness to the outside-representative bound.
5. Open outside this checkpoint: bounded factorization-prefix
   existence, normalization of arbitrary grammar inputs, and the
   minimal-ideal reduction/evidence assembly. No new numbered result
   is counted as complete.
