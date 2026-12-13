# 45. Lemma 5.5 with exact simultaneous padded replay

- `render_layout` reads all unchanged gaps from the original
  word using the actual selected positions of the compiled
  parse. Its cursor is always a source offset. A longer or
  shorter earlier replacement cannot shift the next cut.
- `render_padded` changes the raw edits into edits over disjoint
  padded intervals. The unchanged gap splits exactly into the
  right guard of the previous site, the unedited middle, and the
  left guard of the new site. The two rendered whole words
  agree. There is no parser or reinference on the edited word.
- `exact_multi_site_replay` ties that literal operation to the
  original grammar trees and the actual guarded frames. The
  chosen replacement of every padded site has the very same
  literal word, including both guard copies. Each choice of
  subset produces a real derivation.
- `sites_with_literal_replay` combines the within-lot bound,
  common label, phases and widths, disjointness with protected
  copies, and the exact replay. It also handles a group with
  no sites by leaving the derivation unchanged. The strict
  integral count from checkpoint 43 implies the lower bound
  in the manuscript with no rounding loss.

Regressions use two adjacent-in-order edits that both lengthen
the word and a choice that changes only the second. In each
case the theorem uses their original offsets, and the guarded
spelling has the unchanged left and right copy of each site.

Next: Lemma 5.6 is the strict image-size drop. Define actual
changes of disjoint subtrees inside one aligned source
interval (identity allowed). The minimum image rank is over
attainable short changes, not arbitrary type realizations.
Use the saved padded replay, and covers cut at the raw site
boundaries to reduce the flanks/gaps without touching guards.
Then build the three hypotheses of `exchange_bound`: the
period cutoff, the r-site short displays and shared contexts,
and the short outer context from the original subtree and
a simple reaching path. The exact numerical contradiction
is already available in `level_budget_contradiction`.
