# 292 — Forward replay on complete native derivations

Given a legal singleton-block core and the specified legal private child
and head routes for each old rule, Lean now lifts each old parse tree
recursively to an actual tree of the new grammar. The tuple at the old
label's embedded copy is exactly the original one. The route certificate
asserts only shape/rule legality; the result does not assume any
language inclusion or evaluation contract from the compiler.

Warning-as-error and both named axiom checks passed with no sorryAx.
It remains to materialize a finite grammar satisfying those certificates
without introducing extra derivations, prove reverse decoding, and
establish quantitative size and rule-thickness preservation.
