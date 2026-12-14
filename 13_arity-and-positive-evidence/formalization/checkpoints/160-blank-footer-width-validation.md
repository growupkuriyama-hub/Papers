# Checkpoint 160: the blank-start diagnostic now checks both width bounds

Manuscript source `e6851d8f` (introduction example only after `d87cc0a5`). Proposition 9.2 is not yet fully formalized.

- `positiveWidthThen` places the exact width test after the three
  positivity gates. It clears all five width temporaries before
  entering the numeric suffix, with only the existing product scratch
  allowed to differ from the original shape bank.
- `widthGuardedFooterMachine` physically gates the whole counting
  program on length, positivity and both width inequalities.
- `width_guarded_canonical_test` preserves exact bounded acceptance on
  validated represented tables. The three rejection theorems cover
  bad lengths, zero dimensions and illegal widths of the delimited
  footer, without assuming input cells name valid states.
- Lean test instances pass length and positivity but violate the
  width bound in opposite directions. The interval program itself has
  actual execution regressions at checkpoint 159.

Next: implement a physical range sweep over all cells in their
payload order, rejecting the first cell at least as large as the state
count. A blank-start rejection path for missing separators, independent
standard-workspace enforcement and the streamed reduction also remain.
