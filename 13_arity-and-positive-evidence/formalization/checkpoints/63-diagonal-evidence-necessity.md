# 63: One unavoidable word for all four diagonal lower bounds

Target: fixed manuscript `eba36a2d71f91c1d87789194d2d67562c5e8165f`.
Base: merged PR #541.

- `TestCode.unpadded` gives the precise no-padding diagonal
  singleton-type test. Its unique passing word has length at least
  `2^n`, with linear counted size and successful rule-use thickness
  on the hard target.
- The deleted language is the source language with at least one
  reduced branch. At each positive depth it is nonempty, satisfies
  the same substitution promise, and is presented by the displayed
  required-branch CFG of rank at most two and linear size.
- `MCFGSuccessfulRules` and `MCFGTrimCounted` formalize trimming to
  just the rules that occur in successful trees. The finite rule
  table is exact; tree evaluation and actual marked uses are
  preserved. The native deletion target therefore meets the same
  fan-out-one, rank-two presentation promise. Trimming preserves a
  given bound on live uses; this checkpoint only needs finite
  thickness on the comparison language. Its separate linear
  rule-thickness argument with redundant rules is not claimed here.
- `diagonal_required_word` connects the four necessity clauses to
  the same word. For characteristic samples and semantic locking,
  success on the smaller class of admissible rank-two presentations
  already suffices. A representative of the exceptional root type
  must be that same word. This does not make any assumption about
  a text for the empty language.
- `chosen_word_set_cost` and `lock_cost` check the paper's length
  plus one meter for actual samples or sequences that contain the
  forced word.

Next: the full internal-class representative upper (Corollary 7.2),
then the ordinary/reduced sorted reconstruction test and text
convergence. Theorem 2.3 remains partial. No changes to the
manuscript, PDFs, or vendored P11.
