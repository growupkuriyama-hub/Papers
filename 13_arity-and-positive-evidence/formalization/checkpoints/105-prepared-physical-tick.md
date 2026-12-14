# Checkpoint 105: a single prepared physical source tick

Target: provisional-final Paper 13 at `eba36a2d71f91c1d87789194d2d67562c5e8165f`.

The result `compiled_prepared_active_tick` ties a finite program on
the actual fixed binary tape to `packedOrdinalStep`. Given the
already selected source instruction and populated banks, the
program reads and changes the addressed bit, crosses the separator
without rewriting it, and physically updates the two recorded
source-head registers. The actual resulting columns are the
source successor's work word and head addresses. The instruction's
target control is known from dispatch but is not yet serialized
back onto the tape.

All prefixes satisfy one physical space bound. First-exit
contracts, not arbitrary terminal replay, justify every handoff.
The regression exercises both bit changes, two head increments,
and a deliberately wrong output observation.

Next: join boundary failures and the source's finite action tags
to the same interface, repack the resulting source ordinal,
and implement the virtual-input interpreter before claiming
a physical outer counting machine. Starting from prepared banks
is a stated hypothesis, not a blank-start construction.

Verification: standalone build, 100 executable regression files, and
1,475 axiom inspections passed; no warnings or placeholders.
