# End-to-end update work bound for Paper 11

The polynomial-time part of Proposition 3.4 is now certified for an
explicit reference program under the list-work model described below.

## Certified pipeline

1. **Compilation.** Enumerate the two cuts of each occurrence, compare
   both exterior words symbol by symbol and multiply the letter types.
   Build the literal, merge and concatenation rules. The metered
   spelled-label compiler generates exactly the language of the
   existing word reconstruction, even when the input list contains
   duplicate observations.
2. **Membership and clause preparation.** Generate bounded endpoints,
   include all empty spans and nullable splits, and charge the
   construction of lexical, unit, binary, initial and pool entries.
   The list saturation program decides exactly the compiled grammar's
   language. Comparisons of its word labels are not counted as single
   operations.
3. **Actual first-repeat update.** On each input the list implementation
   checks whether the current code accepts the new word, checks the first
   repeat, and retains or rebuilds the code accordingly. Erasing list
   order and duplicates commutes with every step and whole prefix
   relative to the previously verified executable learner.
4. **Explicit output.** The final work bound charges not only the update
   and its membership query but also the construction of the emitted
   grammar from the new code. That grammar has exactly the language
   of the reference learner's next hypothesis. From a prefix sigma and
   next word x, let \(B=2+\sum_{w\in\sigma}(|w|+1)+(|x|+1)\).
   The kernel-checked upper bound is \(1800B^{30}\) work units per step
   with grammar output. It is deliberately loose, not an optimal degree
   or a benchmark.

## Cost model

A fixed finite alphabet and observer are assumed, as in the paper.
The reference program charges a bounded number of ordinary operations per
list step, letter comparison, observer lookup/multiplication, comparison
of bounded integer indices, and local control step. The returned counter
uses upper charges for primitive operations such as traversing up to the
requested slice bounds. It does not count the instrumentation itself
or claim wall-clock bounds for Lean's compiler, allocator, or a device.
All rule construction and nested enumeration is included; there is no
unpriced full-word equality, set normalization, or membership oracle
in the measured path. The Finset projection appears only in the proof
that the list version agrees with the previous learner.

Full `lake build`, 46 smoke files with warnings as errors, and the full
axiom audit without sorryAx. The smoke files cover typed versus untyped
merging, missing two-sided contexts, empty data and empty words,
preserving the accepted-data code, and the one-time repeat rebuild.
See [the build log](metered-word-update-2026-12-12.log).
No manuscript or PDF changes.
