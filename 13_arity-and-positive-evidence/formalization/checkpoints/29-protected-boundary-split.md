# Checkpoint 29: actual protected pieces split the outer tape

- For a marked refinement of the actual shortest word, every
  internal piece boundary is next to a marked letter, including
  when a short factor is empty. The proof composes the guarded
  boundary certificates when joining neighboring runs and slots.
- The chosen subtree's component tape can thus be factored against
  the exact original flagged words. Every marked factor contains
  only unchanged literals, not a component marker. This rules out
  splitting a subtree component at a slot or run boundary.
- Concrete marked positions are recorded in a finite set. Its
  membership is exactly the protected-position predicate and its
  cardinality is the previously verified marked-letter count.
- Regression: a two-letter block has its initial four copies
  and final copy marked; the middle copy is unmarked. Adjacent
  empty marked factors do not create or move any mark.

Next: use each unmarked run row's component order to instantiate the
exact donor and gap plans. Record selected runs by position, not block
word. Convert the enlarged head supported by the donor budget back
to a slot recipe for the original completion. Build the stage and
Occurrence pair and finish Lemma 4.5 and the witness-length cover count.

Standalone: 25 smoke files, 208 audited declarations, no sorryAx.
