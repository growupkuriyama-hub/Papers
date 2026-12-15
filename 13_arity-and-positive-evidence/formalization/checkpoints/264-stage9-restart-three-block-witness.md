# Checkpoint 264: Stage 9 restart and Three blocks witness

## Baseline

Current bilingual source: `88ce714`, with refreshed PDFs at
`75ac695eb24b96661fb637d6234b44805dc51871`. The previous complete
audit in checkpoint 263 is for `423ea732`, not for this edition.
The active include trees contain 44 numbered entries in each language:
24 lemmas, five corollaries, four theorems, four propositions,
three definitions and four examples (37 mathematical claims).
This is a source inventory, not a count verified for the new edition.

## Newly checked

The new Three blocks theorem (Theorem 2.9, `th:pair`, in both
`classification.tex` files) has a new kernel-checked module:
`P13/ThreeBlockDFA.lean`.

- `dfa_to_three_blocks`: clause (c) implies (b) for any deterministic
  transition function and Boolean acceptance. A separating suffix
  proves distinct states; the common reset gives the rejecting state,
  and both return words preserve either state. The witnesses are
  the explicit powers in the paper, positive, of equal length and
  pairwise distinct. The equivalence is for every word in the positive
  product set, not only for one spelling of a chosen sequence.
- `exposed_to_three_blocks`: clause (a) implies (b) using a total
  word-value map into the fresh-identity extension. The hypotheses
  are the actual two idempotents, absorption on both sides, two
  noncommuting words, a positive word at the lower idempotent, and
  the accepting and rejecting padded products. The result uses the
  original pads, not extra copies before the first block.

Standalone Lean 4.19.0 compiled the module and the imported
`ThreeBlockDFASmoke.lean` with warnings as errors. The concrete
recognizer smoke test includes products with and without the reset
block. Both named axiom checks list only `propext`,
`Classical.choice` and `Quot.sound`; no `sorryAx`.
The full package and baseline regressions are not claimed rerun here.

## Next

1. Complete the finite-semigroup collision and lower-idempotent
   sandwich for (b) implies (a), then connect to (c) for an arbitrary
   complete recognizing DFA. Reuse the existing positive-word
   collision machinery where exact.
2. Formalize the strengthened pair-graph criterion and actual
   quadratic cost (Corollary 2.10); do not reuse the old NL diagnostic
   as though it stated this test-family result.
3. Check Stage 9 Enlarged data, the revised fixed cap and the
   replacement Boolean-emptiness proof; reconcile every active
   bilingual claim against its exact Lean statement and proof scope.
