# Checkpoint 31: compile one marked run's exact donor plan

- From a real aligned reset of a subtree, obtain the common span
  sequence of each original/revised component. A run tape row
  consumes one old location per literal and the full original
  length for each component, irrespective of its revised length.
- For each component occurrence, the actual run-relative substring
  determines an exact donor band and a positive bounded residue.
  Adjacent or separated component bands compose without reusing a
  copy. Their retained addresses spell back the same token row.
- For an interior between the initial four protected copies and
  the last copy, the scan needs only its exact original spelling.
  The moved count fits in the original run, and the actual
  collection preserves language membership and length.
- The regression checks two separated components in the same
  two-letter run. Their old cuts differ in phase. The verified
  result includes their literal order, original run extent, and
  the common budget for the enlarged head.

Next: enumerate the touched runs once from the original aligned
tape; apply the new scan independently to each interior in both
stages. Assemble the chosen run list and all exactly-once component
addresses into the RunStage and OpenSegments certificates. Then
derive the common-record bound and marked-node count. Lemma 4.5
and the overall Theorem 2.4 are not yet complete.

Standalone: 27 smoke files, 222 audited declarations, no sorryAx.
