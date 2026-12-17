# Preserved source address, next-state write and two checked moves

This stage implements the controller-side field updates. Their
addresses are prepared bank columns, not calls to an oracle.
The fixed constant assignment overwrites an arbitrary old word
with a finite state number. The destructive mask-generation
counter now receives a copy of the original work address; its
untouched original column remains available for the head update.
An actual composed routine applies one supplied nonhalting instruction,
writing the packed tape at the old work address, assigning the next
control state, and updating both encoded source heads.
The two endpoint-checked moves are linked with both success flags
retained in the actual physical control. Each command has an
explicit prefix workspace bound and regression checks on a binary
work tape. An arbitrary first return has these same four field
values and endpoint flags. The composed controller neither assumes
an in-range move nor silently wraps an index.

The separate arithmetic lemma `carry_prefix_slice` identifies the
fold of high-to-low binary carries with the exact requested slice,
including an empty field. It is not yet a physical slice extractor.

Next: link the field-update routine with the observed source
instruction, preserving rejection at either end
and canonical halting behavior. The graph-edge predicate and the
original-input/virtual-input separation still need a physical
implementation.

Validation: full P11 build, 154 warning-as-error smoke files, and full axiom audit with no `sorryAx`.
