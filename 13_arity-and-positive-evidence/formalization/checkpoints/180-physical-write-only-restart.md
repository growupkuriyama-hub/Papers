# Checkpoint 180: restart a streaming writer without duplicating output

Source `86e202a2`. No manuscript changes.

A fixed writer can now iterate through a genuine first-exit restart
without reading its output, changing the carried tape or heads, or
emitting on the restart itself. `WriterCall.loop_more` composes the
exact output, debit and bounded first exit across one restart.
`WriterCall.loop_finish` terminates without a restart. This is a
generic iteration rule, not yet a completed matrix-output program.

The physical binary regression takes the restart with a carried tape
bit and would emit an incorrect second bit if the restart allowed
the body's terminal emission. Starting from the other tape bit
exercises the zero-iteration case.

Next: decode each payload address and dispatch the cell job, then
instantiate the verified output loop on those calls.
