# Checkpoint 10: executable collecting scan

This implements the current Theorem 3.5 proof, not the legacy prefix
table. The state contains an ordered list of the cuts and their extra
exponents, and an unprocessed suffix. The next length-`c` block is
either appended once or matched with its original key; in the latter
case exactly that exponent increases and its zero-exponent spelling
is returned to the front of the suffix. The implementation processes
zero-length inputs as well.

The checked invariants in `P13/CollectScan.lean` are:

- The step exists whenever a full block remains. The suffix decreases
  strictly on both branches, so the original length is sufficient fuel.
- All stored keys have length `c`, are pairwise distinct, and have
  cuts whose side types agree.
- The whole reconstructed word preserves the extended type (including
  the empty-word case), length, each letter count, and distributions
  in every language with the two-hole promise.
- At termination, the remaining suffix is shorter than `c`.

A closed two-letter example checks that scanning two equal full blocks
collects the second loop at the first block. A separate example checks
the empty input. The proof is audited alongside all earlier results.

Theorem 3.5 is not yet marked complete. Next, connect the distinct-key
invariant to the finite family of regular expressions and its *one*
free exponent per key. Then meter lookup, suffix splitting and
concatenation in the executable scan and output rendering. For product
typings the existing `subTwo_joint` and the component projections
transport the semantic statement to independent tests.

Standalone result: ten smoke files and 63 audited declarations;
no `sorryAx` or warning.
