# Metered physical walk returning without touching caller registers

Only Paper 11 formalization files change.

`framedWalk` composes the existing physical countdown controller, its acceptance-to-first-return transformation and the live stride. `framed_return_sound` turns any legitimate bounded return into an indexed walk; its result is the exact accepted even-lane state woven with the unchanged original auxiliary lane. `framed_return_complete` gives such a return for every indexed walk, with the doubled virtual time budget and prefix space bound. These statements hold on the explicitly reflexivized graph input and a prepared eight-column even bank. A new executable regression checks the actual graph-walk return with nonzero odd-lane data intact, absent-edge and invalid-guess controls.

Next: prove the even-lane bank/head frame at every successful return, then use the now-independent odd lane for the ordinal survey's index, total, test flag and parameters. Set up the even bank for each invoked walk, collect the returned count, and proceed to the next-level and layer controllers. The packed implicit graph evaluator from original work-tape programs remains open.
