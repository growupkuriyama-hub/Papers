# Lean checkpoint: linear-length type-table counterexamples

- Scope: active word-only Proposition 6.2, on main 31b03c2.
- **PROVED**: the exact short negative certificate. If an onto word
  typing fails (F), a transient idempotent has two noncommuting positive
  names of length at most twice the semigroup size. The fixed-fibre
  result also works for non-idempotents.
- A shortest labelled path never revisits a vertex. Prefixes have length
  at most |S| from the fresh identity; suffixes from old vertices have
  length at most |S|-1 because they never visit the fresh identity.
- An edge word and the destination's vertex word end with the same
  suffix. When both commute with the reference name, they are powers
  of a common root. Cancel that suffix to compare the two prefixes,
  allowing whole root copies at the left. This relation composes along
  any accepting path. Checking one vertex word in addition to each edge
  word removes the need for a coherent shortest-path tree; the bound is
  unchanged. An executable implementation need only compare two
  concatenations, without computing the root.
- Next: implement the bounded path tables and multiply the oracle-free
  costs for the tests; the full proposition is not yet marked checked.
  No manuscript, PDF or other paper was changed.
