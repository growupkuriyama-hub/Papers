# Checkpoint 166: exact open-track first exit and forced prefix

Manuscript source `e6851d8f`; no manuscript changes.

- On an initially unmarked auxiliary track, the physical guest
  simulation is the unchanged original binary program.
- `open_compiled_first_exit` lifts the first exit of a two-track
  allocator through its compiler and then the unmarked track wrapper.
  The intermediate reading, writing and shifting controls cannot
  be taken for an allocator return. The bound holds on the physical
  allocation trace.
- The new forced-prefix interface lifts through linked callers,
  preserves exact acceptance when removing known deterministic setup,
  and lifts a whole continuation's all-branches space bound through
  a deterministic first-exit call.
- Actual microstep tests run a small allocator through the wrapper:
  the first three steps are not exits, the fourth is.

Next: use these interfaces to assemble the actual blank allocator,
fence installer and bounded diagnostic, and prove the resulting
unrestricted binary machine meets its work-space bound on every branch.
