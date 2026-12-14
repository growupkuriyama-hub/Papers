# Checkpoint 245: exact physical clock and state guards

Baseline for the manuscript is unchanged at `423ea732`. The two
virtual-graph ordinal divisions now run on the actual tape.
`implicit_decode_first` divides both original vertex numbers by the
protected configuration count S. The source quotient is accumulated
from one, yielding the required next-layer index without a separate
increment. Clock, configuration remainders, work and input heads, both
markers and every caller-protected graph column are checked.

`implicit_graph_final_first` tests the source ordinal against S(S-1):
copy S² and subtract S, then compare. It does not read the original
input. `implicit_graph_transition_first` rejects a wrong layer,
accepts a stuttering edge, and calls a supplied local instruction test
only for a non-idle adjacent-layer pair. It has no premise on the
output of an unused branch. The actual local instruction test and the
header required to run the whole graph query are still separate.

`wide_packed_active_first` handles the next wider-bank step: after
subtracting the two terminal codes, three physical divisions recover
the entire work word, both original-machine head positions and control
from an active packed configuration. All digits outside the selected
embedding survive. Accept and reject ordinals need separate branches.

Warning-as-error checks passed for both affected smoke files, exercising
the physical tape: exact final ordinal, earlier-layer and neighboring
negative flags, wrong clock layer, idle, both results of a mock live
instruction test, and the rejection of a false expected answer. The
packed decoder checks a nonzero control, both heads and work word, the
least active ordinal, and a negative control with the wrong head.
The named axiom audit excludes sorryAx, and all 211 frozen hashes match.
No manuscript or PDF edits.

Next: finish exact numeric header preparation from the blank input
and the prepared local test: classify terminal ordinals, unpack a
live source and a target while retaining caller data, seek once to
the source input head, check the fixed finitely many instructions,
restore the caller, and connect the physical graph/DFA writer. Standard
reduction composition and the independent completeness result remain open.
