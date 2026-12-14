# Checkpoint 199: source payload arithmetic

A physical aligned bank computes (mw), (n(mw)) and (n(mw)+n)
in separate registers. In particular the transition sweep is not fed
the final-flag suffix. The complete first exit returns the same heads,
all non-temporary register values and the bounded binary trace.
The bounds hold for every three fields at most the raw input length;
the arithmetic does not assume the shape test will accept.

The smoke test includes a final-flag suffix of length three and
tests that the start state survives. Next compare the full length
with the literal separator position, check the start and canonical
width, then call the physical range sweep on the shorter prefix.
No changes to the manuscript or PDF.
