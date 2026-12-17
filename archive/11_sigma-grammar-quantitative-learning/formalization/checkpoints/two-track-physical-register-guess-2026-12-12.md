# Physical nondeterministic register write

Base: main `c7c9252` (PR #402). Only the Paper 11 formalization is changed.

`TwoTrackGuess` scans an interleaved, already allocated C-column binary bank. It chooses one bit per row, at the selected column only, then rewinds to the left delimiter. The control tracks a column of the fixed layout but not the input length, register width, or guessed vertex. The read-only input and its head are unchanged. Other columns, delimiter cells and exterior work cells are preserved.

- `first_exit_for_stream` proves first exit in exactly `2*(C*W)+2` virtual steps for every choice stream and bounds every prefix. `compiled_for_stream` provides the binary replay in exactly `8*(C*W)+8` steps.
- `exact_first_exit` gives the converse for arbitrary finite first-exit choice words, including varying ignored choices. `never_accepts` rules out shortcut acceptance in this component.
- `realizes_value` proves that each number less than `2^W` can be the output, not just numbers observed in finite tests.
- Smoke tests cover several destinations and values, ignored choices, width zero, retained cells, and an intentionally incorrect expected guess.

Next: combine with a nondestructive comparison to the stored graph size to restrict candidates to `0 ≤ v < N`. Then compile the counting control loop and connect the packed implicit configuration graph. These steps, not the 17 already checked paper results, are the outstanding extension toward an independent binary-tape proof of NL = coNL.
