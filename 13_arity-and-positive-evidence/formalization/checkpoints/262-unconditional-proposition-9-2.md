# Checkpoint 262: unconditional standard-model Proposition 9.2

**The full current complexity conclusion is kernel-checked.**
The manuscript and PDFs remain unchanged: TeX `423ea732`, PDF
`eb465df1`. Both editions have the same 59 numbered entries:
52 mathematical claims, three definitions, and four examples.
The verified result is
`P13.Diagnostics.ReachabilityDFA.proposition_9_2 :
 FixedLogspaceComplete RawPositiveTyping`, with no extra theorem
arguments for standard complexity results.

1. `VirtualAllocator`, `VirtualBlankBase` and `VirtualBlankFinish`
   allocate an affine logarithmic workspace from the literal original
   input and a blank work tape. The first physical replay determines
   the downstream input limit. Each later bit is recomputed from the
   original input at the downstream head ordinal. Neither the output
   word nor the configuration graph is copied to the work tape.
2. `VirtualBootLink` connects the deterministic startup to the
   prepared nondeterministic protocol. All prefixes, including
   partial or rejected paths, retain the binary logarithmic bound.
   Every accepting downstream path can be reproduced with its
   actual output, and every accepting composed path is sound.
3. `deterministic_logspace_compose` and
   `logspace_recognizer_preimage` are now derived facts in the fixed
   binary machine model. The no-choice recognizer case is handled
   separately by a rejecting machine. Its proof does not introduce
   a precomputed virtual input, a composition oracle, or NL=coNL.
4. The theorem combines those two facts with the real arbitrary
   nonacceptance-to-DFA compiler at checkpoint 255 and the total
   DFA-emptiness-to-typing reduction. It preserves the manuscript's
   positive polarity. Edge cases and malformed literal input
   encodings are handled by the earlier raw-input theorems.

Verification at this checkpoint: standalone package build,
concrete proof smoke with an empty virtual input and a successful
nondefault downstream branch emitting on its last step, twelve
named added axiom checks, and all 211 immutable snapshot hashes.
A complete clean rebuild, all smoke files, and a combined audit are
recorded separately when completed. Historical conditional theorems
remain available as intermediate results, not as assumptions of the
final theorem.
