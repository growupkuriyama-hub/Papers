# Checkpoint 133: reconcile the stage-4 manuscript and its DFA gadget

Current manuscript source: `606e14b5`, merged by PR #613 and built
at `90f96a8e`. The bibliography and presentation changes do not
invalidate the exact prepared verifier. The manuscript's proof of
Proposition 9.2 now uses [Fleischer and Jack, Lemma 4.9](https://arxiv.org/pdf/1811.00060v2)
instead of the earlier acyclic-graph gadget. Both implications of the
new construction are machine-checked.

- In the empty-DFA case, `empty_every_square` proves for every
  nonempty gadget word and every state that reading the square
  sends it to the sink. The proof separates level-increasing
  words from words containing a reset; neither argument presumes
  that the starting state was a DFA-reachable state.
- In the nonempty case, a shortest accepted word stops at its
  first visit to a final state. Its tagged copy followed by either
  reset label has the same idempotent action, fixes the distinct
  sink and start, and gives two words that do not commute.
- `table_condition_iff_empty` verifies the condition for the actual
  numbered table with `n*n+1` states and `m*n+2` labels, via the
  labelled pair theorem. The duplicate labels are not collapsed.
  The source start is assumed nonfinal, as in the cited gadget.
- The finite proof does not yet implement the paper's logspace
  transducer on a blank tape. The reduction currently names
  its semantic output `table`. The older verified DAG reduction
  is retained separately. Standard-machine blank initialization
  remains independent of the choice of hardness proof.

The new paper numbering, quantitative proposition, rule-test
definition, binary lemma and fixed-cap corollary are tracked in
COVERAGE.md. The fixed-cap conclusion and no-cap conclusion now
have separate rows; no efficiency claim was imported from one
case to the other. No TeX or PDF file was edited.
