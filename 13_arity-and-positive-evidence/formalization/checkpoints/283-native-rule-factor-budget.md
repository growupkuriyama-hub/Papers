# 283 — Fixed-cap factor budget on actual native rule displays

Connects checkpoint 274 to the actual linear nondeleting MCFG rule.
The total number of slots in its rows equals the sum of children's
fan-outs, not an independently supplied count. Thus rank at most c
and fan-out at most f give at most fc slots. The display is exactly
the concatenation of the supplied left context pieces, evaluated native
rows and trailing context piece; the proof identifies the literal spelling,
not just its length. A good singleton-block presentation then generates
displays in exactly the capped domain of checkpoint 279, with the
required normal-form hypotheses on the fixed pieces and names.

Lean 4.19 warning-as-error and three named axiom audits passed with
no sorryAx. Actual construction of the singleton-block presentation
and the final native labelled-witness alignment still remain.
