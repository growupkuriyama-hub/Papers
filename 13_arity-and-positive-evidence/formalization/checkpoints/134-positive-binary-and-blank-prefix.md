# Checkpoint 134: positive binary normalization and blank input prefix

Target: stage-4 manuscript `606e14b5`, as merged in PR #613.
No source manuscript or PDF changes.

## Lemma 7.6

`positive_binary_form` now joins the properties of a single grammar.
It removes labels with no positive parse or no productive reaching
context from the already positive binary grammar. Every retained
label has a parse bounded by the **original** rule thickness and a
context in the restricted grammar. The actual positive sentence
containing a retained label is witnessed by
`Live.occurs_in_positive_sentence`. The language is exactly the
old language minus epsilon, and the number of labels is at most
eight times the counted size. When the positive language is empty,
the live presentation can have no initial labels. The binary
grammar datatype has no empty production.

## Proposition 9.2 (still partial)

`sweep_bank_right` and `sweep_bank_left` move between delimiters
without changing the input head or any cell. They work even if an
interior scratch separator is distinct from the true end marker.
`fixed_pad_aligned` joins a scan, fixed-many zero-row appends and
a rewind. It checks the exact bounded replay and every column's old
numeric value. The two-step-direction regression verifies both
actual padding and a sweep past a scratch separator.

`blank_padded_first` starts on an actual blank tape. From an input
of length N it obtains the length counter, restores the work head
to the left delimiter, and appends any positive **fixed** number
k of zero rows, returning with exactly `Length.width N + k` rows
and all numeric columns still zero except the length. The theorem
given k constructs finite control depending on k. It must not be
read as a single machine for input-dependent k.

Next: after the fixed 22-row block, process original rows one by one
using a scratch bit reserved in each original row (the original row
boundary can be marked by a non-delimiter). Append eight rows per
marked original row using the fixed eight-row block. Restore the
scratch markers and prove exact width `9*Length.width N+22`.
Then parse a dimension encoding, check shape and state bounds, and
link to the prepared fixed verifier. The whole result of Proposition
9.2 is not yet proved on a standard blank-start machine.
