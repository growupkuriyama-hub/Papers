# Checkpoint 36: a genuinely unmarked subtree avoids every marked letter

- Attach production origins to the outer frame's unchanged
  literals, leaving each selected component as a separate hole.
  Erasing the attached origins gives exactly the existing
  component tape. Filling its holes with the actual typed
  origin lists gives the complete word's production-origin tape.
- An original absolute index inside one of those holes has
  an origin address extending the selected subtree's address.
  A mark there would therefore have included the subtree root
  in the set of marked ancestors.
- The per-subtree record bound now applies to any actual frame
  whose root is outside that marked set, without a separate
  hypothesis on component interval avoidance. The regression
  checks a mark inside a different interleaving child's component.

Next: partition the actual derivation into marked nodes and
maximal unmarked subtrees. The marked ancestor set is prefix
closed. Charge each maximal unmarked subtree to one marked
parent and use the grammar's rank bound. Use the weight identity
at each marked production for the local literal cost and sum
the checked unmarked-child bounds to obtain (B). The NFA
construction and the wider Theorem 2.4 remain incomplete.

Standalone: 32 smoke files, 264 audited declarations, no sorryAx.
