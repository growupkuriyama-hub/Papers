# Checkpoint 261: exact prepared composition, all branches

Manuscript unchanged. The prepared composed binary program has
verified downstream behavior via the actual virtual input feeder.

- At each downstream step, the scheduler makes exactly one choice
  of the original machine, obtains the virtual symbol from the
  protected input feeder, and reads the real recorded control and
  work bit. It updates the selected downstream state. Its optional
  output is emitted once at the physical return, even if that
  chosen step halts.
- The command protocol proves completeness with the exact
  write-only output and soundness for every accepting branch.
  A separate resource theorem covers every arbitrary physical
  prefix, including reject and prefixes stopping mid-packet. The
  proof applies to the binary compilation, not just the macro
  model. The nondefault-choice regression verifies the distinction
  between deterministic and nondeterministic downstream behavior.
- The four longer native regressions for the upstream feeder
  (left marker, actual bit, right marker, negative control) also
  completed successfully. Their tested source is preserved
  separately in `tests/VirtualInputFeederNative.lean` so this costly
  regression is not part of the fast smoke loop.
- Standalone build, prepared smoke checks, eleven named axiom checks
  and all 211 immutable hashes pass.

Next: initialize the two machine frames and the actual virtual
length on a blank tape. Apply the prepared contract on the exact
result of that initializer, specialize the same binary construction
to recognition and deterministic write-only composition, and finally
call `proposition_9_2_of_virtual_input`.
