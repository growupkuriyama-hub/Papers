# Checkpoint 209: valid-source control path to the canonical writer

The physical numeric and parsed-source gates now return the preserved
bank frame, not just acceptance. On the genuine accepting raw input
the final frame retains the state/letter/width/start registers, zero,
and output ordinal zero. The proved continuation is instantiated with
the real canonical writer, rather than an accept verdict. On exactly
its returned tape and input head that writer has the bounded accepting
trace and emits the correct literal target.

The control-flow call and the continuation's write-only stream are
proved separately: the outer validator still lacks a combined
write-only channel. Wrong-length fallback was already routed in
checkpoint 207. Missing syntax and numeric failure still need to
select the fallback in the same fixed writer. No manuscript or PDF
changes.
