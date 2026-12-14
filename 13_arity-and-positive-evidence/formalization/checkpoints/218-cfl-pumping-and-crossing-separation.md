# Checkpoint 218: the crossing language is not context-free

The ordered (not merely Parikh) pumping conclusion is derived from
actual nullable binary CFG parses. Pick a parse of the same word
with the fewest nodes. A deepest repeated-label subtree has simple
children, so the entire pumped window is bounded by (2^{|V|+1}).
Removing the intervening one-hole frame strictly decreases the
number of nodes. Thus its two outer factors cannot both be empty,
even in a grammar that has empty productions and unit cycles.
Repeat the identical literal frame to obtain a parse for every
pumping index, including zero.

The existing finite binary compiler transports exact words both
ways, so `finite_cfg_pumping` applies to ordinary finite CFGs with
arbitrary right-hand sides. Apply its zero case to the verified
short-window obstruction of checkpoint 193. The result
`crossing_not_generated_by_cfg` closes the non-CFL clause of
Example 3.7 without an external pumping-lemma assumption. The
regression includes a binary parse with both a nullable side and a
unit step, as well as the impossibility assertion for arbitrary
finite CFGs. No changes to the manuscript or PDFs.
