# Checkpoint 207: actual fallback routing on wrong source length

A shape-checked source writer now silently reads the real raw header,
executes the real length comparison, and routes its negative return to
the fixed negative writer. From a blank input tape, every syntactically
parsed but wrong-length input has a bounded accepting output trace;
every accepting trace emits exactly the fixed negative target. The
other branch is independent of this statement and can be any writer.

The smoke case omits a final bit, and its unused other branch emits
a different short word. A generic first-exit-to-accepting-output link
provides the bounded composition without assuming a right first-exit
tag. Other malformed cases and the valid-source continuation are not
yet joined. No manuscript changes.
