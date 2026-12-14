# Checkpoint 210: physical writers at negative numeric verdicts

A generic silent-prefix dispatch now reaches the actual fixed negative
writer whenever a Boolean-returning physical routine reports failure.
Its concrete accepting output is bounded and unique over all accepting
traces, independent of the unselected writer.

The real exact-width comparison, a strict two-column comparison
(for start/state count or zero/alphabet count), and the real transition
sweep have checked failure-output branches on their prepared banks.
The regression obtains a genuine raw header with oversized width and
start equal to the state count and demonstrates both fixed outputs.

The remaining work is serializing the successful handoffs across these
guards into one fixed write-only program, and making missing delimiter
failure select that same output. This is not yet a totalized reduction.
No manuscript or PDF changes.
