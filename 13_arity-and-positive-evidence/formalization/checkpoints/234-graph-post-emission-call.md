# Checkpoint 234: the physical graph writer's post-emission call

Isolate the part after a single output bit from the unchecked full
writer. The ordinal's end register distinguishes transition
payload from final flags. The actual guard is silent, restores
its tape and returns complementary continue and stop tags for
the exact endpoint; its explicit debit is 4*(128*width)+3.

graph_after_first joins a real ordinal increment to the guard from
an aligned prepared graph bank. It advances exactly once, keeps
all other designated columns and markers, emits nothing, and leaves
a checked aligned first return. It does not assert a uniform
combined numerical debit or a complete blank-start writer.
graph_cycle_exit_partition proves that the combined return
predicate is exactly these two modes.

This separates the next step: join checkpoint 232's emitted-bit
return to this continuation without unfolding both machine control
sizes; then instantiate the generic loop of checkpoint 233.
