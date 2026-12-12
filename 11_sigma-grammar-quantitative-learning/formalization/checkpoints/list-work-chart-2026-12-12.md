# List-work model and costed saturation

This checkpoint establishes the reference cost model needed to move
beyond a count of chart clause visits.

- A word comparison counts its spelling steps, including the empty
  check; its result is verified against actual list equality. It
  is not a unit-cost comparison of two arbitrary-length words.
- List mapping, filtering, concatenation through flat-map, and the
  Boolean scans have compositional cost and length bounds.
- The list saturation program filters a fixed finite pool at each
  round. In particular, duplicate candidates cannot cause the state
  to grow on each round. It has the same accepted derivations as
  the earlier fixed-point chart, and its cost includes list
  traversals, clause checks, premises, and the supplied comparator.
- Factor occurrences are constructed by two nested measured split
  enumerations. Their values agree with all left/factor/right
  decompositions of the data. Empty data and empty factors are
  distinguished by the occurrence list itself.

The work units are list steps and primitive operations; this is not
a claim about the wall-clock performance of Lean's compiled binary.
The new list chart has not yet been wired to the entire word update
by this checkpoint.

Full build and 44 warning-as-error smoke files, plus the complete
axiom audit. See [the log](list-work-chart-2026-12-12.log).
