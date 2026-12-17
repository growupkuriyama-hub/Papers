# Masked packed write as a literal binary sweep

The packed single-bit XOR agrees with adding or subtracting the
corresponding power of two (or leaving it unchanged). Given a prepared
mask register and the correct old bit, the existing wide-column
arithmetic executes that exact update on the literal binary tape and
preserves other columns, outside cells, the read-only input head and the
certified space bound. The regression covers setting, clearing and
leaving unchanged a bit of the same word.

The mask-generation loop, checked old-bit reading and the complete
implicit-graph evaluator remain separate; paper sources are unchanged.

Validation: full P11 build, 141 warning-as-error smoke files, and full axiom audit with no `sorryAx`.
