# 69: Native output grammars compiled from the finite test catalogue

Target: fixed manuscript `eba36a2d71f91c1d87789194d2d67562c5e8165f`.
Base: merged PR #547.

- `TupleTestCatalogue` executes the finite product and filter
  across all ranks and chosen sorts. Completeness and soundness
  are stated against the exact local row and name tables.
- `NativeLearnerTable` compiles those tests into one counted native
  MCFG, giving every rule a finite native identity with its actual
  children. There is one fresh start with links to accepted root
  names, and literal constants for raw positive data. The latter
  cover data even when they are outside the reduced name inventory.
  The grammar ranks are bounded by `max 1 R`.
- The ordinary and reduced constructors run the native substring
  query chart on precisely this table, with the empty word handled
  by a separate data bit. The reduced constructor takes the bounded
  word inventory for the current cutoff as an input. The template
  pool keeps only variable rows or a single lexical letter there.
- `tested_names_equiv` proves the local distributional conclusion
  in any promised comparison language containing the data, with no
  presentation of that comparison language. The proof that **every
  entire generated tree** satisfies the same invariant is not
  claimed by this checkpoint.

Next: prove the named-tree induction and its fresh-start cases
for global soundness, replay the annotated target into the native
hypothesis from its certified witness set, then certify the sparse
inlining/size transformation and aggregate time. Theorem 2.3 and
Propositions 7.3/7.5 are still partial. No edits to the manuscript,
PDFs, other papers, or vendored P11.
