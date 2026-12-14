# Checkpoint 162: exact blank-start decision on every delimited input

Manuscript source `e6851d8f`. Proposition 9.2 remains incomplete at the
standard-machine and physical reduction interfaces.

- `sweep_footer_then_frame` puts the real cell scan after a checked
  initializer for the cell count, and an actual rewind and one input
  advance. The guard admits the continuation only when every cell is
  in range. The temporary scan columns are cleared on the success arm.
- `validated_footer_exact` proves that the actual blank-start verifier
  on `encodeTableFooter F` accepts exactly when the header is valid and
  the literal payload denotes a diagnostic-positive transition table.
  Neither validity nor an in-range `DensePrefix` is an input promise
  for this theorem. The proved acceptance notion is bounded-work-tape
  `Accepts`, with the same prepared cap as before.
- A Lean regression has three correctly sized cells and a valid header,
  with the last value equal to the state count. The real verifier
  provably rejects this input. Checkpoint 161 executes both early and
  late failure paths at the prepared cell-scan level.

Next: connect missing-separator rejection to the full blank-start
program so the exact language is established on *all* raw inputs.
Then close standard-machine space enforcement and the streamed
Fleischer–Jack reduction.
