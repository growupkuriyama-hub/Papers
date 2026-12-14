# Checkpoint 115: callable physical oracle on raw running vertices

Proof baseline: `eba36a2d71f91c1d87789194d2d67562c5e8165f`.

- The one-letter and full-alphabet query paths now write the actual
  result to a caller column. A linked epilogue restores the read-only
  input head to the left end and the work head to the bank entry,
  and preserves the protected registers. The framed scan theorem
  strengthens the former scan's return contract without duplicating
  its induction.
- A fixed schedule copies arguments from protected columns into query
  scratch columns. The physical table-oracle proof verifies every
  argument copy, and evaluates the selected job by literal transition
  table access rather than an indexed oracle. Executable regressions
  include a one-letter hit, an alphabet-scan hit, and a miss, with
  the actual answer register and neighboring columns inspected.
- One fixed program now decides an edge between two raw running
  vertices from the prepared numeric layout. It links both ordinal
  decoders, a non-wrapping predecessor computation, the nondestructive
  guard tree, and the real edge jobs. The resulting tape bit agrees
  with `enabledIndexed`; every prefix is space-bounded and the
  runtime has an explicit debit.
- The physical kind guards also distinguish the start, accept and
  running routes from their numeric codes. This checkpoint does not
  link the entry and accept action routines into the full raw edge
  oracle. Blank-start layout construction for that oracle and the
  outer inductive-counting machine remain separate obligations.

Verification: standalone build, 116 executable regression files, and
1,615 axiom inspections passed; no warnings or placeholders.
