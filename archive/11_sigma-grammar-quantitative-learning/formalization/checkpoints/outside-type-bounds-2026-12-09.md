# Conservative literal rules and outside-type bounds

## Checked

- **Literal extension.** Replacing every new leaf by its actual old
  derivation preserves type and full word distribution. Language is
  unchanged; every newly realized pure label and letter already had
  an old pure witness. The table supplies a literal for every eligible
  realized pure cell, uniformly bounded by the many-sentinel estimate,
  with at most one added word per label/letter pair.
- **Typed shortest derivation.** Minimize expanded length, then number
  of derivation nodes. Same-type contraction proves a height bound by
  the number of label/type pairs. Every pure subtree over an eligible
  idempotent letter is short at that optimum.
- **Factor pieces and arithmetic.** Stop at the first wide node with
  common idempotent type. The outside ideal condition descends to
  the nonempty factors, and each remaining piece is a singleton or
  pure. A depth bound h gives at most 2^h pieces. A subtree without
  a strictly internal piece boundary lies in a single piece; at each
  depth every other subtree can be charged to a cut. This gives the
  explicit bound (1+2*2^h*N*|M|)*max(1,C), with C the pure-literal bound.
- **Actual aligned slices.** A width fixed by the typing gives a
  literal block name for each idempotent. Raw fibre commutativity
  transfers via injective expansion. Guarded factors use the ambient
  onto typing for the threshold, without assuming that the block
  typing is onto. Trimming preserves the language and the ordinary
  shortest-yield bound and gives actual reaching contexts.
- **Combination.** Given uniform bounded prefix certificates from
  a factorization forest, every outside type at a reachable label of
  the trimmed slice has a short same-type distribution representative.
  At a compatible aligned context, restoring the literal remainder
  gives raw word-distribution equivalence. The literal end of the
  slice may overlap the original operand remainder.

## Not yet checked

- Existence of the bounded factorization forests used by the
  manuscript. It is an explicit hypothesis of the Lean theorem,
  not an axiom declaration.
- A single split-augmented grammar and the proof that each raw
  label/operand gives the required reachable aligned slice cell.
  The suffix split and the raw distribution transport are now
  checked separately. The old-alphabet binary expansion of the
  literal additions and raw nullable-input normalization are separate.
- Minimum-ideal shortening in Appendix A and the final displays
  and evidence bounds. Theorem 7.1 is still partial; the count of
  complete numbered results remains 8/23.
