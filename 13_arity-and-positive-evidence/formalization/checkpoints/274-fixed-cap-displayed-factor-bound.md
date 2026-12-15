# 274 — Displayed-word factor bound at fixed cap

Stage 9, learning.tex, the witness paragraph of the fixed-cap corollary.
The rule's output components are lists of terminal letters and named
slots, with no two terminal letters adjacent. A component containing v
slots has at most v+1 letters. Summation over d output components gives
at most 2v+2d+1 factors when including the d+1 outer context pieces.
When v ≤ fc and d ≤ f this is the stated 2fc+2f+1 bound.

The formalized display lands in the exact AtMost bounded-product domain
of checkpoint 273, not just a length bound on the output. Empty pieces
are omitted without modifying the displayed word, so the proof does
not require the positive basis to contain epsilon. The smoke fixture
saturates the budget at f=2, c=1 and tests an invalid adjacent-letter
component. Lean 4.19 warning-as-error and three named axiom audits passed
with no sorryAx.

The adjacent-letter condition and slot count are assumptions here. The
grammar-level chain construction must still establish the first,
including a component with no variables, rank zero, and the thickness
bound. The native learner and the full bilingual audit are not closed.
