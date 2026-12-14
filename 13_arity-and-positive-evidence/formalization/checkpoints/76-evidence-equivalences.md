# Checkpoint 76: all four evidence equivalences

Manuscript eba36a2d71f91c1d87789194d2d67562c5e8165f. Base #554, standalone verification.

* Theorem 2.3(a)--(d) now has one matched theorem, `evidence_boundary`.
  In each implication on the failing side, the same rank-two hard family
  yields a datum longer than the proposed C(g+T+1)^D bound. The two positive
  compiler constructions and the exact representative bound feed the reverse
  implications. The computation-time sentence is tracked separately.
* Counts for every rank and sort, the tested native rule table and the name
  space are checked. The ordinary pool is bounded by (D+1)^3 for D equal
  to the total cost of the finite input. Ordinary and reduced row budgets
  are explicit; the reduced row budget is independent of data at a fixed
  cap. This is candidate/encoding enumeration counting, not yet total bit
  complexity or actual metered runtime.
* Section 8.2: a product typing preserves the entire membership vector.
  The exact finite bounded-product cover suffices for arbitrary Boolean
  combinations. An epsilon-free block counter emits one index per completed
  block; its accepting paths are exactly the nondecreasing index sequences
  spelling the word. Repeated and ambiguously spelled blocks stay distinct.
  The next step is the exponent/Parikh grammar and effective semilinear
  decision.
* Corollary 7.7: componentwise equality implies equality on literal
  separator serialization in the product, including after image restriction.
  This gives the exact semantic promise and the label-distribution transfer.
  Fully connecting concrete regular DFA cells and bounds is separate.

Targeted build and smoke passed; full standalone audit required for merge.
The manuscript, PDFs and exported Paper 11 tree remain unchanged.
