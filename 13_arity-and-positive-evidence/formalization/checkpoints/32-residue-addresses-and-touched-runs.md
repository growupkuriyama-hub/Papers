# Checkpoint 32: the indexed residue tuple and number of touched runs

- Each actual component address occurs exactly once in the
  original outer tape. A retained tape with the same address
  counts gives a unique positive residue at every coordinate.
  Spelling any selected subrow with this tuple gives the exact
  already-verified local retained word, even when component labels
  appear in a different order than the tuple indices.
- The per-row estimates sum to `M+3D(M+d)`, with (M) the total
  inserted length and (d) the subtree fan-out. The normalized
  tuple lands in the finite record code type used by the earlier
  counting proof. Code equality is exactly normalized tuple equality.
- The number of rows with any component is at most (d), since
  the whole tape has exactly (d) component markers. Together
  with the protected-row rejection, only the touched run interiors
  enter the head comparison.
- The regression checks reverse component address order, a literal
  separator and an empty row; duplicating the tape is detected by
  the address count.

Next: retain the slot and run identity through the exact marked
tape split. Reassociate the flat rows into one sequence of original
slots and their pieces (one row for a fixed word, three for a
run). Select interiors containing at least one component, and label
them by their ordinal in that fixed list. Use that ordinal list
for both OpenSegments and RunFrame, independently of any reset
selection. Then pass the tuple assembled here to the global
collection and record comparison. The final height/mark charge
and Theorem 2.4 are still pending.

Standalone: 28 smoke files, 228 audited declarations, no sorryAx.
