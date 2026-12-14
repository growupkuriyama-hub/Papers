# Checkpoint 211: canonical output through the real shape router

The success arm of the physical verdict writer now replays the
caller-supplied continuation with its exact output. The unused
fallback cannot emit. The same fixed shape-routed binary writer
has a bounded unique output on every canonical DFA source and on
every parsed source with wrong length. On canonical inputs the
output is the full Fleischer–Jack table; on the wrong-length
inputs it is the fixed negative target.

Two bridge lemmas permit composition without losing output: an
accepting virtual continuation from a physical writer call, and
a return from a verified bounded binary output to the matching
virtual trace. The smoke test exercises the two branches of the
same writer. The remaining numeric and missing-separator branches
are not yet joined into this fixed writer. No manuscript changes.
