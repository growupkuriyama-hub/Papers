# Checkpoint 112: physical alphabet scan

Proof baseline: `eba36a2d71f91c1d87789194d2d67562c5e8165f`.

- One actual binary-tape program scans the letters in descending order
  from a prepared remaining count at most the alphabet size. It
  decrements that register, restores the first source state from a
  protected column, runs two original-input cell reads, and tests the
  two computed targets. A failed comparison restarts the same fixed
  controller; an exhausted count returns false without another query.
- `alphabet_scan_physical_first` connects the first physical exit to
  the exact indexed `seek` predicate. The trace has an explicit
  per-iteration debit, preserves protected and caller columns, and
  bounds workspace at every prefix. Replays cover a match on the
  first or a later letter, exhaustion, and zero starting allowance.
- `running_rank_split` inverts the eight numerical fields of an
  encoded running diagnostic vertex. This is arithmetic, not yet the
  physical unpacking of the diagnostic ordinal. Physical vertex guards
  and the outer counting controller also remain open.

Verification: standalone build, 113 executable regression files, and
1,555 axiom inspections passed; no warnings or placeholders.
