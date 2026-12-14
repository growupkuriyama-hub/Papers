# Checkpoint 175: generate a unary footer field on the real output tape

Source `86e202a2`. No manuscript changes.

- The driver emits an event only at the command return, never from
  internal arithmetic steps. `replay_live_writer` composes the exact
  streamed word with the physical register trace, including back edges.
- `physical_unary_field_output` executes on the actual binary work
  tape. Starting with a selected counter equal to `v`, it writes
  exactly a false delimiter and `v` true bits. It writes even a zero
  field's delimiter, clears the selected counter and preserves all
  other columns and both endpoint markers.
- Its supplied trace costs at most
  `4*(v+3)*(4*(C*width)+3)` binary microsteps, within the original
  bank's space. This is a trace replay result, not yet a composable
  first-exit statement for all unary fields.
- Three executable regressions check zero, positive and full-width
  counters on the actual compiled writer. Five named axiom checks and
  211 immutable hashes pass.

Next: strengthen replay to first exit; connect the selected output
cell arithmetic and link three unary field calls to the payload loop.
