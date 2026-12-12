# Paper 11: token-list invariance and logical exchange

Working base: b43fcecf62dcddf3e1a9b979bfae4cba0f274ecf (PR #350).
The intervening manuscript commit 9388de6 changed one introductory
term in both languages. The lower-bound proof source is unchanged.

## Checked

- Extract source tokens by filtering the actual absolute offsets
  of a half-open factor. The extracted lists concatenate across
  any cut, and the full encoded word decodes to exactly its source.
- Common literal prefix and suffix contexts have the same token
  lists. No two-token assumption is needed for these exteriors,
  since an identifying prefix or suffix of each owned codeword is
  completely visible.
- For a literal factor containing two consecutive tokens, another
  occurrence has the same phase and the same source token value
  at every relative offset. A token not first has its identifying
  prefix in view; a token not last has its identifying suffix in view.
  A list containing two different letters ensures two consecutive
  physical token positions lie inside the interval.
- The equal-middle-token branch forces the entire two source words
  equal under common literal contexts, including the zero-token and
  one-token cases. The unequal branch uses the source-factor lemma
  to transfer acceptance to the logically spliced source word. The
  two cut residues of the replacement agree with those of the
  original occurrence.

## Main remaining step

It is still necessary to show that encoding the logically spliced
source word gives precisely the literal prefix / replacement /
suffix splice. The source acceptance result by itself does not
imply that statement. Use an ownership test at each cut: at residue
r the token lies on the prefix side iff r > offset. The codeword
identified by the owning fragment determines the complementary
fragment; prove this separately for both boundary codewords. There
is no overlapping boundary-codeword case in the unequal-token
branch. The final lower theorem also needs the two explicit
grammar presentations and quantitative size/thickness accounting.

Only Lean files and checkpoints changed; manuscripts and PDFs
are unchanged.
