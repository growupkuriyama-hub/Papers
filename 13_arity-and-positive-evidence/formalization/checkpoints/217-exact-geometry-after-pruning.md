# Checkpoint 217: exact geometry bounds after discarding unused labels

The historical failure at `86e202a2` is now repaired in both TeX
editions by [PR #703](https://github.com/growupkuriyama-hub/Papers/pull/703)
(`500d92db`). No manuscript edits in this checkpoint.

* `exact_geometry_thickness` identifies the **least positive** rule
  thickness (T) (the max-with-one convention) and a shortest plan with
  (	aule Tle |G|(1+	au)). Neither goodness nor non-adjacency is a
  hypothesis of this numerical comparison.
* Under rule trim, `label_trim_iff_has_all_heads` and
  `label_trim_iff_productive` show that requiring every declared label
  to occur in a successful tree is equivalent to requiring a rule
  headed by each declared label, and to requiring all labels to be
  productive. This is exactly the missing assumption.
* `geometry_after_pruning` gives both numerical bounds, the original
  per-rule letter bound, and the common contexts after removing only
  unused labels. The least (T) is **the same** for the original and
  the pruned grammar. The language does not change, the presentation
  size cannot increase, and the contexts accept the original language.
  Part (a) is separately verified with exact intervals at arbitrary
  derivation addresses (`addressed_node_intervals`); it does not need
  pruning. The original two-name counterexample is a regression:
  after discarding its extra name the least thickness and the
  nonterminal parameter are both one.

## Alignment with the revised manuscript

Both editions count a nonterminal as occurring when it is the head
of a node in a successful tree. Definition 2.3 therefore defines
the nonterminal parameter only where its minima exist.
With these hypotheses, `corrected_geometry_short_witnesses` applies
directly, and `addressed_node_intervals` supplies part (a).
The no-loss pruning claim matches `prune_only_unused`. The stronger
explanation in Lemma 2.5 matches `local_yield_survives`,
`decorated_live_copies` and `maxTau_preserved`: any local derivation
of a live copy can be grafted into a successful tree; every old live
label has a live copy; merging preserves total yield length.
The obsolete rule-only counterexample is retained for regression.
