# Checkpoint 227: group-only cancellation for Stage-5 A.3

The prior proof of the heavy-antichain bound used ambient Rees
coordinates and two protected buffers. The revised proof in PR #707
works in one local group, without choosing a Rees presentation.

- Each unchanged long gap enters the minimal ideal and factors
  through the chosen idempotent. Factorizations are selected
  consistently independently of the shortened yields.
- The contribution between two neighboring gap factorizations is
  exactly one element of the idempotent corner. A shortened yield,
  including an empty one, changes only its own corner factor.
- Compare the ordered products after each initial segment of
  substitutions. There are more stages than corner elements.
  Cancel the common left and right factors inside the corner group,
  then put the original prefix back. Only the nonempty differing
  interval is played; the original ambient type is unchanged.
- The same actual nullable derivation replay and spacing cutoff
  `2k+(k+1)(c-1)` finish `marked_antichain_group`.

No ambient-semigroup cancellation, commutativity, nonempty
replacement, or extra minimum-representative assumption is used.
