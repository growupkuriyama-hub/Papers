# Lean checkpoint: deterministic transition-input time bound

- **PROVED**: the indexed adjacency/mark RAM procedure of Proposition
  6.3, from explicit letter-action tables. Generate the ordered-pair
  graph and its transpose, run reverse search from the diagonal, find
  components in two DFS passes, then scan the original labelled edges.
  Parallel edges with different labels remain distinct.
- **PROVED**: the result of every modeled execution is true exactly
  when (F) fails for the canonical generated semigroup. No
  multiplication table of the generated semigroup is constructed.
- **PROVED**: every modeled execution costs at most
  100*(|Q|^2+1)*(|Sigma|+1). For positive dimensions this is at most
  400*|Q|^2*|Sigma|, the manuscript's asymptotic bound.
  Elementary operations are reads/writes of indexed cells, adjacency
  entries, and loop/word-sized counter steps. Lean functions and
  finsets are the extensional state specifications, not a guarantee
  of constant-time execution by Lean's evaluator.
- Regression: two parallel neutral labels trigger failure; deleting a
  label or marking no pair mergeable gives an unchanged positive test.
  An end-to-end modeled execution on two states verifies the failure
  result and its exact conservative bound.
- Remaining for this proposition: machine-level NL completeness.
  No EN/JA manuscript, PDFs, or other paper edited.
