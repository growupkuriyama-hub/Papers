# Checkpoint 214: one serial physical writer for length and domain

The same fixed write-only binary program now checks shape, strict
start range, and nonempty alphabet in order. A failing check
writes the fixed negative table; a canonical input reaches the
genuine table writer. The domain success calls restore the work
head by a physical one-row retreat and forward the real preserved
bank. Both acceptance and uniqueness of emitted bits are proved,
at the common standard bound.

The test uses four actual raw inputs on the same writer: wrong
length, out-of-range start, empty alphabet, and a canonical DFA.
The exact-width and cell gates already have individual failure
routes but are not yet serialized into this same writer. Missing
delimiter output remains separate. No manuscript modifications.
