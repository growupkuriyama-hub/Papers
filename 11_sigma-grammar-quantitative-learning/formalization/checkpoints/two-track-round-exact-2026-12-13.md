# One complete checked reachability-layer round on the fixed tape

Base: PR #434. Only Paper 11 formalization changes.

The real controller decrements the outer query ordinal, guesses and verifies either outcome through the reset-and-check subroutine, increments the next-layer total only after a certified true response, and returns when the ordinal is exhausted. No subroutine can bypass its dispatcher. The soundness invariant counts the still unprocessed tail, plus an owed increment between a successful true check and its actual addition. Every bounded return is at the odd delimiter, keeps the source, depth and previous count, and has the exact resulting count. A bounded return exists with the correct guesses. Starting with N pending ordinals and a zero round counter, that resulting count is literally the cardinality of the next reachability layer. The physical checks cover both example counts and two wrong guesses.

Next: prepare the outer query/counter at the start of a layer, then transfer the returned round count into priorSlot and advance depth. Iterate until N-1 and use the final target-absence test. Blank start, whole-run time accounting and implicit configuration edges still remain separate. This is the next-layer round, not the complete NL = coNL machine.
