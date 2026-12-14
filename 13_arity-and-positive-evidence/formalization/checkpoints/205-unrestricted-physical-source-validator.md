# Checkpoint 205: unrestricted binary source recognizer

The same real source validator is now an unrestricted standard binary
machine. A forced blank allocation installs an actual auxiliary tape
fence before the rest of the compiled checker is run. Every branch,
including every malformed input, stays within
`4608 * bitlength(L) + 11780` work cells on length-`L` input.
Unrestricted acceptance is equivalent to the exact bounded machine
from checkpoint 204, hence to the canonical nonempty-alphabet DFA
encoding. Every successful run has a polynomial-length witness.

Regressions link a valid final one-state source and an invalid
oversized width to the unrestricted accepting and rejecting
specifications. A separate all-traces test has no input validity
assumption. This is an exact recognizer, not yet a write-only
fallback reduction on malformed sources. No manuscript or PDF changes.
