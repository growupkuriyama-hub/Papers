# Resetting the inner survey in place before an outer-round query

Base: PR #432. Only Paper 11 formalization changes.

The literal three-command routine loads the vertex count from the even dimension register into the inner index and clears the inner count and test flag. It preserves the caller's source, depth, query ordinal, prior count and outer count. It returns the same-width bank at the payload origin with the input head unchanged, ready to call either returning census test. The proof applies to all first returns, and its deterministic replay has an explicit time bound and bounded prefixes. Native checks start with deliberately dirty scratch values and verify both supplied choices give exactly the same correct field-by-field reset.

Next: construct the outer query decrement and next-count increment around this setup and the exact returning edge test. At each nonzero query ordinal, after decrement branch on the guessed membership bit, run the corresponding returning edge survey, and increment roundSlot iff true. At round end copy roundSlot to priorSlot and advance depth. The physical outer induction, blank start, complete time accounting and implicit configuration graph remain open. Coverage of the paper's 17 numbered results is unchanged.
