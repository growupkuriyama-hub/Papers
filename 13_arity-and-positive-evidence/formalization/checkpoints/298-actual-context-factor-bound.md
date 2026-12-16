# 298 — Fixed-cap domain for a genuine context filling

Verified the precise factorization of a native tuple-context filling:
left context, actual rule rows expanded with named children, the
d-1 positive internal gaps, and right context. Every factor is either
a supplied normal-form context/name piece or one letter. The verified
factor budget is 2fc+2f+1, with no extra phantom gap after the last
output component. This is the same native filling operation used by
the characteristic sample construction.

Lean 4.19 warning-as-error and named axiom checks passed with no
sorryAx. The next step instantiates this theorem on the normalized
ordinary witnesses of the compiled grammar.
