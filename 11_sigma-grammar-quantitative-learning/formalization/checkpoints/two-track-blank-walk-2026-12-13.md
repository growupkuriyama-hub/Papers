# Blank-start explicit reachability on literal binary tape

Base: main after PR #418. Only Paper 11 formalization files change.

`blank_walk_iff` proves exact physical reachability from the initially blank work tape for the explicit reflexivized graph word. The physical header loads N, source and target. A three-command deterministic prefix moves the target out of query scratch, copies N into the fuel register, and decrements it to N−1. The original graph and its reflexivized encoding have the same reachability. A conservative larger workspace accounting for the widened delimiters is proved harmless by the new `*_within` soundness lemmas.

`blank_walk_costed_iff` includes allocation, header parsing, setup and the countdown walk in the witness time bound. `blank_binary_space_exact` identifies the physical bound as 16W+31 with W the width of the input length. The binary smoke starts from the actual blank state and checks a real outgoing arc, an absent arc, and rejection of out-of-range choices.

Scope: graph words with the declared encoding, successful witness time and workspace plus the exact acceptance relation. This is reachability, not the nonreachability census. Next give the survey/controller additional persistent registers while the walk uses its own bank, transfer first-exit/witness and frame contracts, and fill the count/layer loops. The source program's implicit configuration graph still needs its own physical local evaluator.
