# Checkpoint 18: repeated labels and the shortest-parse height bound

This closes Lemma 4.2, with the same finite alphabet/grammar model,
positive components, both good-rule conditions, and the fixed
epsilon-free NFA as input.

- `replace` accepts only a subtree with the same full label (symbol
  and all component endpoint pairs). Summation over the unchanged
  children shows that a strict decrease of the child weight or node
  count gives the corresponding strict decrease at the parent. Equal
  child yields leave the whole parent tuple identical.
- `Route.find_subtree` follows an actual parse path. Weight and node
  count are nonincreasing down the path, and equal weight implies
  componentwise identical tuples after the dependent cast, by
  checkpoint 17. Paths may stop at arbitrary nodes.
- `Route.repeated_improves` contracts either a repeat of the root's
  label or one below it, propagating that change through the
  surviving ancestors. This gives a strictly lighter tree, or a
  strictly smaller tree producing the same tuple. An equal-weight
  change of the word would not justify the manuscript's tie break.
- `exists_annotated_height_bound` starts with the actual run on an
  ordinary parse and chooses a concrete annotation without changing
  the tree. Weight minimality for runs with those root endpoints
  and node minimality for the same tuple exclude repeats. Counting
  distinct labels gives the exact (Nq^{2f}) bound.

Regression: a grammar with a letterless unary identity around a
leaf has an actual path with a repeated full label. Their weights
agree but the node count drops, and the wrapped parse cannot be
minimal.

Next: use the annotated height in the postorder reset argument
(Lemma 4.4), starting with the additive change
(t_v+sum_{uprec v}	au(u)-	au(v)) and a precise frontier of maximal
visited subtrees. Record the short-use thickness assumption by a
specific parse witness per rule. The linear-size epsilon-free
automaton recognizing independent slot patterns is a separate
construction to connect the abstract NFA theorem to (q=O(m+1)).
Do not count either result as the full MCFG evidence theorem.

Standalone result: fifteen smoke files and 118 audited declarations;
no `sorryAx` or warning.
