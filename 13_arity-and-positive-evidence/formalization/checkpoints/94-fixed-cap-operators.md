# Checkpoint 94: instantiate the fixed-cap runtime bounds

Target: provisional-final Paper 13 at `eba36a2d71f91c1d87789194d2d67562c5e8165f`.

1. `ordinaryRun_correct` and `ordinaryRun_steps` start at the raw
   evidence words. There are no external row budgets: the actual
   substring pool bounds the literal-block and name catalogues.
   The resulting parser agrees with the previous ordinary operator.
2. `longestInput_exact`, `fixedReducedRun_exact`, and
   `fixedReducedRun_steps` compute the longest datum (including the
   zero cutoff), enumerate bounded exponents and compile the exact
   reduced hypothesis. Its regular filter is realized by the direct
   checked skeleton recognizer, not by an opaque regular-expression
   matcher. Its input alphabet, short blocks and skeleton inventory
   are fixed control data. The compiled size, candidate cardinalities,
   and costs are explicit polynomials for fixed caps and observer.
3. `verified_oneHole_update` transfers the metered rank-unrestricted
   word learner to the exact word learner in the Paper 13 coverage.
   One update, including its grammar output, has debit at most
   `1800 * (2 + prefix mass)^30` in the existing work model.

The ordinary/reduced budgets include hypothesis construction and the
query; the fixed typing and alphabet can be precompiled. These are
elementary list, letter, finite observer, index and arithmetic work
bounds, not timings of Lean or a chosen compiler. The separate proof
of exact first-repeat text behavior remains as in Lemma 7.6; the
end-to-end bounded inclusion decision is the next checkpoint.

Nine reusable word-runtime files were copied into this paper under
`P13/WordRuntime/` from the Paper 11 source tree at main commit
`153b93b6a8790d88a481a4472e3e9ff595bdda1a` (Paper 11 P11 source tree
`6708787b9782bebefcc732a637892b41d2751224`). Only import paths have
changed. They refer to the preexisting local WordWork module in
`P13/DiagnosticSupport/`; all other base imports are local to Paper 13.
The original snapshot of 211 files has not changed.
