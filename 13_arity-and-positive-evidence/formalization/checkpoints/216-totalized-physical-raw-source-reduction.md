# Checkpoint 216: total physical reduction on arbitrary source bits

A seven-state input-only scan counts separators up to four and exits at
the genuine right endmarker with the tape unchanged. The two exit tags
decide exactly whether the raw source syntax parses. A missing delimiter
routes to the literal fixed negative table. The other route physically
rewinds and uses the serial numeric checks and emitter of checkpoint 215.
There is one fixed binary writer for every bit string, not a family of
programs selected using the host parser.

`totalized_dfa_reduction_all_raw` gives an all-path work-space bound of
`2304 * inputBits N + 5890` cells and an explicit polynomial terminating
output trace. The deterministic writer's output is accepted by the
unrestricted standard target iff the raw input encodes a valid
positive-alphabet DFA with empty language. Malformed numeric and
syntactic inputs both produce the fixed negative target. The regression
exercises the empty source, a short delimiter sequence, a parsed bad
cell, and both choices of whether the canonical source's start is final.

This closes the physical source-to-target reduction. The standard DFA
source complexity theorem cited in the manuscript is not reproved here.
Neither the manuscript nor its PDFs are changed.
