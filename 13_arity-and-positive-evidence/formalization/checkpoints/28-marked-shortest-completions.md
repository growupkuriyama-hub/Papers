# Checkpoint 28: marked refinements of actual shortest completions

- On each positive tested slot of a completion, use the joint
  two-hole normalizer. This preserves the observer type, slot
  membership, whole-word distribution, and length. If the original
  completion was shortest, the refined word is still shortest for
  the same pattern and language.
- A single positive exponent for the product of the two typing
  semigroups makes the block values idempotent under both
  morphisms. The formalization uses a checked fixed uniform
  exponent; the polynomial bounds do not require a numeric choice
  of its factorial value.
- A bounded base power splits into a power of that uniform block
  followed by a short remainder. Runs have at least six copies:
  the first four and the final copy are marked, and the nonempty
  interior is unmarked. A shorter power is all marked. Each base
  factor contributes at most six block lengths of marked letters.
- Expanding the actual refinement locally inside each slot and
  then concatenating gives exactly its normalized completion and
  at most `m(1+6bD)` marked letters, with `D=cρ`. The regression
  covers two distinct observer tests, a literal separator, a long
  run with a two-letter block, and exact mark flags and widths.

Next: show each refinement boundary is adjacent to a protected
letter or is exterior (also when a short factor is empty), then
apply the marked-tape split from checkpoint 27. For each selected
run build its common stage frame and original tested-slot
`Occurrence`. The remaining global proof of Lemma 4.5 and the
mark/cover count are not yet complete.

Standalone: 24 smoke files; 200 audited declarations; no sorryAx.
