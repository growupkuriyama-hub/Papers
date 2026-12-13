# Checkpoint 27: simultaneous exact cuts at marked boundaries

- If a marked letter lies in none of the chosen subtree's components,
  the cuts immediately before and after it divide no hole. The
  exterior cuts are unconditionally safe.
- A safe cut physically splits the common token tape and does not
  split a component. This token split works with either the old or
  revised filling; the revised numeric offsets can differ.
- For any factorization of the original word whose boundaries are
  either exterior or adjacent to avoided marks, Lean constructs one
  simultaneous factorization of the tape. The old filling of each
  tape row equals the exact original word of that factor, not just
  a word of the same length. The factorization also spells every
  reset word on using its corresponding filling.
- The regression splits on either side of a two-letter component
  bordered by marked literals and rejects the cut inside the
  component. Both the positive and negative controls are checked.

Next: represent each parsed observer slot as a sequence of its
literal/remainder pieces and periodic powers, with the first four
and last copies separately kept. Include an explicit slot/run
index for each piece. Apply the cut theorem to its flattened original
piece words, then use the component-local exact donor certificates
from checkpoint 25. In the original argument all run heads live
inside their respective tested slots; build the Completion.Occurrence
recipe for the enlarged heads using that fact and the certified
remaining copies. The marking/cover estimate, general Lemma 4.5
and Theorem 2.4 are not yet closed.

Standalone: 23 smoke files, 190 audited declarations, no sorryAx.
