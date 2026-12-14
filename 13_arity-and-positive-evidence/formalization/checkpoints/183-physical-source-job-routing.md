# Checkpoint 183: choose the exact source job by physical guards

Source `86e202a2`. No manuscript changes.

The fixed equality-only guard tree distinguishes the dead row,
both reserved reset labels, layer mismatch, the last usable layer
and advance. `fj_job_route_exact` identifies its choice with the
mathematical job, and `fj_job_route_first` connects the selected
job continuation using an actual trace. Nothing about the source
final bit is assumed in those routing guards; the actual source
read is a separate continuation.

For later joins, `GuardTree.correct_one_trace` proves that the
guard returns the whole tape unchanged. One supplied proof for
the selected job, on that particular tape, suffices to compose
the guard and its time bound. No arbitrary-tape bound is required.

Six finite regressions include both reset labels, row zero,
the last layer, a mismatch and an advancing edge.
