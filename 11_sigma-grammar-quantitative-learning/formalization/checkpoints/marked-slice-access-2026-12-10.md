# Marked slice access (Theorem 7.1)

Baseline: main 9c69835. Formalization only. Statement coverage remains
8/23. The current PDFs renumber the shortening result to Theorem 2.4
and the minimal-ideal reduction to Proposition 7.4.

## Verified

1. `Product.lift_context`: a context with separate left and right
   transducer runs lifts to the exact product cell. A silent sibling
   becomes a unit edge with its actual intermediate state.
2. `aligned_focus`: a nonempty aligned operand in a marked raw context
   yields a reachable trimmed slice label with two empty buffers, even if
   an exterior emits no tokens.
3. `SuffixAugment.expose`: a single conservative grammar exposes the
   core at the designated child of the old occurrence. The width-one
   product keeps the label-specific suffix condition. Nonempty remainders
   have exact literal parses; the empty remainder uses a unit edge.
   Original labels, product labels and literal helpers all have the
   required ordinary thickness bound.
4. `raw_outside_of_slice_bound`: split the original yield at the largest
   aligned prefix, treat the all-remainder case directly, transfer each
   actual outside-type occurrence to the augmented slice, and restore the
   old remainder to the short distribution representative. An outside
   raw type forces the nonempty core to be outside as well (ideal
   absorption). The trimmed label comes from an actual context, not an
   initial-state relaxation. The final representative need not derive at
   the old raw label.
5. `raw_outside_representative_of_forests`: the per-context cost becomes
   a uniform bound in the original number of labels and ordinary
   thickness. Slice-state and augmentation-label counts and monotonicity
   of all bound components are checked. For fixed observer parameters the
   bound is polynomial; bounded factorization prefixes still enter as
   explicit certificates, not a new axiom or an implementation of Simon.

`CFGMarkedSliceSmoke.lean` checks a noninitial core whose prefix and
entire remainder are both erased at the outside, the empty remainder
unit edge, and the impossibility of an empty literal-helper parse.

## What to check next

Proposition 7.4 is the next high-risk proof. Formalize the independence
of gap contributions with changing anchors in a completely simple
minimal ideal, then attach the noncommutative interval replacement to
actual disjoint CFG subderivations. The orientation `new * old⁻¹` is
already proved in `GroupPrefixSplice.lean`; it must be applied to the
group contributions, not directly to ambient semigroup values. The
remaining open components of Theorem 7.1 also include forest existence,
nullable-input normalization and the final evidence-bound assembly.
