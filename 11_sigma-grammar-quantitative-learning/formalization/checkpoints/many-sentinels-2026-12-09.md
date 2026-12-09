# Many sentinels and isolated letters: verification checkpoint


- `Literal.Span.ofStart` constructs the selected-code decomposition from
  literal offsets. Genuine partial cuts carry an index and offset;
  `Span.splice` restores them from matching boundary records without
  decoding concatenated words. `Span.count` identifies exactly the extra
  marked start when the right endpoint cuts a code.
- `GrammarCut.Data.exchange` plugs a genuine donor parse at the same
  nonterminal. Fixed exterior pieces are clipped by absolute positions;
  the accepting roots may differ. `GrammarCut.inside_perm` normalizes the
  accepted splice at its exact virtual value, then proves equality up
  to permutation of the inside indices. The proof uses superincreasing
  weights, not pairwise distinct literal spellings.
- `GrammarCut.interchange_bound` chooses an actual balanced cut for every
  accepted permutation and obtains simultaneous lower and upper bounds
  on records. `SharedSentinels.retained_interchange_bound` supplies the
  codes and the fixed valid filler; `Grid.eliminate_eligible_scales`
  handles the integer threshold, loss of scales and small-list case.
- `CanonicalWindow.residue_unique` verifies that two exact finite
  residue tests have the same modulus, and that a singleton is not
  periodic. `representative_from_shared_sentinels` obtains a short
  positive pure word, retaining the original yield when its value
  is small and reducing modulo a witnessed letter period otherwise.
- `ParseContext.exists_short_reaching` shortens any supplied reaching
  context to length at most `N*T`. The shortest path has no repeated
  labels; replacing each sibling by an ordinary shortest parse does not
  change any of the rules on the path.
- `many_sentinels` combines both short-yield and dense-sentinel cases,
  verifies the representative's original type, and proves distribution
  equivalence for every pure yield of the label. Its budget is an
  explicit polynomial in `N,T` for fixed `S,q`: the degree and the
  finite number of summands depend only on the observer, and the positive
  exponent is provided uniformly by `exists_uniform_semigroup_power`.
  A representative need not be a yield of the label.
- `isolated_representative` discharges the guard hypothesis with
  threshold one, including the vacuous case with no mixed words.

Theorem 7.1 is still partial. The next target is the positive binary
grammar construction and thickness bounds for aligned block slices,
then the factorization-forest reduction of arbitrary outside types
and the minimal-ideal shortening of Appendix A.
