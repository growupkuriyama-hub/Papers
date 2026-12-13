# Checkpoint 25: exact donor plans at prescribed offsets

- For each concrete component row, start at its offset in the original
  run. Split the original substring at the old lengths of the chunks,
  even if a replacement component now has a different length. Thus
  donor copies from equal-looking stretches cannot be counted twice
  by matching them against a different occurrence.
- The resulting cells spell the revised component before collection,
  and spell a bounded positive residue after collection. Their exact
  moved count is the sum of the selected donor contributions. Their
  original intervals are in order and lie inside that component.
- Given nonoverlapping ordered component intervals, join their bands
  in the same run, including unchanged exterior words as plain cells.
  The budget is automatic for the joined row, and the enlarged head
  still fits in its original run with at least four copies left.
- The regression has two old stretches of different phase separated
  by an old length-two component replaced by a single marker. It
  checks the old offset window, the exact revised word, and the
  room for the enlarged head in the original run.

Next gate for Lemma 4.5: compile the tree path to the maximal unmarked
subtree into a linear list of original literal letters and component
indices. Align that tagged list to the slot-wise factorization into
marked positions and periodic runs. This supplies the original offsets
for the theorem here and all shared exterior letters in checkpoint 24.
Split the original slots at the resulting enlarged heads to discharge
the Occurrence recipes. Keep the untouched literal/test order as a
checked equality, not a new hypothesis on the grammar.

Standalone: 21 smoke files, 179 axiom audits, no sorryAx.
