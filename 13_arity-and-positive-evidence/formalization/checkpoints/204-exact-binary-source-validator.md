# Checkpoint 204: exact compiled source validator

The fixed binary program now recognizes canonical DFA sources
with nonempty alphabets on **arbitrary raw bit strings** at the
explicit bound `2*(128+128*diagnosticRegisterWidth(bitlength L))+1`
for input length `L`. The proof runs the actual blank input loader,
full length check, strict start and nonempty alphabet guards,
canonical width comparison, and physical transition-only sweep.

On syntactically parsed inputs, an arbitrary continuation is
entered exactly when the pure canonical validity checks pass.
Its successful input head is immediately after the transition
prefix, not after the final flags. If syntax is missing, the first
loader cannot accept or return, so no later guard or continuation
can accept. The compiled acceptance iff checks both directions;
the accepted strings are literally those produced by the DFA codec.

Regressions cover a final one-state DFA, an oversized but otherwise
well-shaped width, out-of-range start, out-of-range transition, and a
missing separator. This establishes **bounded** binary validation,
not an unbounded all-branch resource theorem or a writer that emits
a fallback target for malformed sources. The existing write-only
reduction is still checked on its canonical source domain. No
manuscript or PDF changes.
