# Response to the TCS #1-lens follow-up

Reviewed against the [follow-up on the 29-page version](tcs1_lens_2026-12-07/FOLLOWUP_2026-12-07.md).
This was an AI mock review, not a journal decision.

1. **Cut lemma.** The shared argument now recovers roles and reads the
   phase index and flanking phase words from the fixed siblings, and identifies
   the spine/off-spine status via the anchor. Each native code spells out (a)
   ground marks, (b) spine-factor uses, (c) off-spine plug sets, and (d)
   same-typed shared applications. The exceptional mirrors and the mixed-depth
   NAND check are spelled out, with an explicit exclusion of their other uses.
2. **Length and explicit output.** Replaced the former Section 9 witness
   with the native negated-projection tree. Every complete-letter boundary
   has type zero on the reset-free spine, giving (3\cdot2^n-1)
   mutually distinguishable subtrees and the same lower bound on
   single-terminal RTG nonterminals by a same-type grafting argument.
   The input SLP still uses (O(n^2)) gates. The distinct-endpoint comb and
   conditional fixed-unary comparison are [archived](../archive/pre-followup-2026-12-07/README.md).
3. **Type filter.** Moved the untyped counterexample for the repeated-delimiter
   unary witness to immediately after the output-fibre lemma. No conditional
   companion theorem is used.
4. **Reproducibility.** The independently implemented Claude checks and their
   original logs are preserved under `research/native-coding-reproduction/`;
   the manuscript pins the commit. The original review provenance is preserved.
5. **Edits and bibliography.** Removed the hard page break; distinguished rule
   arity, the NAND tag height and the resetting idempotent; verified Kasprzik's
   TR 12-4 (2012) and Almeida–Margolis–Steinberg–Volkov, Proposition 2.3.
   For negated projection the removed tree is smallest at n=1,2, ceases to be
   smallest at n=3, and first exceeds the all-reset tree at n=4. For implication
   it already exceeds the all-reset tree at n=1. Cited Lohrey et al.'s example
   unambiguously.
6. **Infinite target.** Added a rank-zero XNOR example whose language is
   untyped substitutable but is not a union of output fibres. The example
   does not claim higher-sort substitutability.

Verified the LaTeX build, native gadget and sort-two regressions, pair test on
all onto two- and three-state tables in the stated binary signature, exact
size calculations, and C++ exhaustive cut checks through level two on
negated projection and implication. The prior level-one NAND runs and
level-three projection/implication logs are pinned; they are finite
checks, not substitutes for the all-level proof. Author approval remains
pending.
