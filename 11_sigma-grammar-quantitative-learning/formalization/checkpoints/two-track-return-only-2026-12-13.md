# Safely embedding a physical command as a returning call

Base: PR #428. Only Paper 11 formalization files change.

The generic return-only adapter rewrites raw halt-accept instructions into absorbing rejection, so acceptance can only occur in the enclosing dispatcher. It neither adds nor removes a valid first return, and preserves all prefix-space bounds for such returns; a valid return always passes through live states. The dispatcher rule inverts padding, eliminates direct subroutine acceptance, and characterizes successful execution as one genuine returned block followed by the dispatcher continuation.

Regression tests distinguish a raw accepting branch from a true returned control state and verify that only the latter survives the adapter. This applies in particular to the ordinal census, whose nested lookup uses internal arithmetic controls and whose outer count and flag checks must not be bypassed.

Next: apply the rule to the four-site flagged survey, and finish its exact ordinal induction. The survey input is still an explicit matrix. The checked outer rounds, blank start, and original-input implicit graph evaluation remain distinct obligations.
