# Checkpoint 249: a chosen physical step and successor repacking

Paper 13 target remains the bilingual mathematical manuscript at
`423ea732`. This checkpoint changes neither version nor either PDF.

`wide_next_action_first` composes the actual work-word patch and
checked input/work-head movements in one wide caller bank. Its
prepared word and head layouts are disjoint. The trace preserves
the outside frame, exact updated packed word and valid moved heads.
`wide_next_action_good` proves a true control tag iff both
bounded moves succeed. In a failed move the intermediate work
word is not mistaken for an accepted successor. Both input and
work-head overruns are tested.

`wide_pack_configuration_first` physically re-encodes a live
successor in the exact mixed-radix ordinal format. The three
Horner sweeps use only eight selected columns, protect the
comparison target outside their layout, and include both reserved
terminal ordinals via the prepared word-plus-two accumulator.
The physical round-trip test vectors match checkpoint 245:
ordinal 287 encodes the nonzero source fields, and ordinal 2
is the least active state. An incorrect expected ordinal fails.

Both direct smoke files passed with warnings as errors. The
standalone root build, four named axiom audits and 211 immutable
snapshots passed.

Next: link a single selected instruction to ordinal equality.
Treat `accept`, `reject` and either invalid bounded move as a
constant ordinal comparison with 0 or 1. For a successful next
instruction, physically stage the moved heads, the updated word
plus two, the three saved radices, and the selected target control
for `wide_pack_configuration_first`, then compare with the
unchanged proposed target. Do not unpack the target unnecessarily.
Dispatch the fixed finitely many choices from the source control
tag, actual input-observation tag and old work bit. Preserve
required metadata and leave graph-query scratch outside the
writer's protected columns, or restore it explicitly. Then link
the full non-idle transition to the closed blank preparation and
DFA writer. The independent closure route in checkpoint 248
still requires the nonacceptance compiler and deterministic
logspace composition / recognizer preimages.
