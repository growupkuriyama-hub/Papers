# Checkpoint 168: literal source-side reads for the printed reduction

Manuscript source `86e202a2` (PR #652). Section 9 is unchanged. The unrestricted verifier itself is
already exact at checkpoint 167.

- The source DFA has one concrete read-only tape: fixed-width
  transition cells, the final-state bits, and four delimited unary
  fields (n,m,w,q_0). The two record types therefore cannot silently
  be read from separate mathematical oracles.
- The transition prefix is a literal `DensePrefix`, and each final
  flag is at (n m w+q+1) in input-head coordinates. The source
  input length is given exactly.
- The two checked physical calls read a selected transition cell and a
  selected final bit on this same tape. They give exact first exits,
  the needed address hypotheses and explicit tape/time frames.
- Regression checks the complete small tape, both final bits and
  the transition prefix.

Next: prepare the numeric source and output address fields on the
physical bank and compute the selected Fleischer–Jack cell, then
generate and stream its bits and the unary output footer. The new
calls take prepared addresses; they are not the complete emitter.
