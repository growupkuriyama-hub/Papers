# Checkpoint 145: exact returning countdown walk on the table prefix

The source target is `777d73eb` (PR #627), after the abstract revision
`2f621d07`. The latest revision aligns the grammar-size notation and
leaves Proposition 9.2 unchanged. The proposition remains partial.

- Parameter `N` is the actual input tape length; `n*(m*w)` still
  specifies the numeric table and its capacity. The proof uses
  `DensePrefix x w d` only where a move reads that table.
- The four sites of the actual walk now refine their indexed commands
  on the same physical input. The count, choice, move and finish use
  their existing controls. The raw-input APIs specialize the new ones.
- The compiled walk accepts exactly the indexed bounded walks.
  Its returning binary variant gives an aligned bank with the goal
  reached and fuel zero, preserves protected columns on every bounded
  successful return and uses the existing explicit witness debit.
- `survey_walk_block_sound_on` and `survey_walk_block_report_on`
  package the same verified return as a survey call.

Next connect the flagged survey and its physical edge probe to this
input, then carry the same input through the round and depth loop.
Only afterward compose from the blank initializer and separately
settle malformed-input handling. No manuscript or PDF was edited.
