# Checkpoint 22: disjoint original and revised intervals of actual reset stages

- The full postorder construction now returns an alignment witness
  for every emitted state. Each fixed subtree carries its exact
  original occurrence, not merely the same nonterminal label.
- Compiling the witness yields a shared list of spans for each
  component. An unchanged letter has the same one-letter expansion
  on either side; a replacement span stores both positive component
  words and its child address/index. Concatenation follows the
  grammar rule's variable order. Both expansions recover exactly
  the corresponding ordinary yields. Linearity preserves the total
  inserted mass across all component rows, including when different
  children interleave.
- Cumulative lengths produce disjoint half-open intervals. The
  extracted substring is exactly the checked original/revised word
  of each span and the two projected span lists preserve order.
- Grouping consecutive unchanged letters gives at most one more
  old stretch than inserted components in each row. Positive
  inserted components have count at most their total mass. Thus a
  whole frontier of mass at most (HT) has at most (HT+d) old
  stretches across its (d) components. Once each old stretch can
  be clipped to (3D), the sum of residual lengths is bounded by
  (HT+3D(HT+d)).

Regression: two different child components interleave to spell
`aab#ccd`. Resetting both subtrees spells `xx#yy`. The two
half-open interval lists give different offsets but keep the same
four child/component tags in the interleaved order.

Next: clip any old stretch in a marked-run power into a partial
left copy, at most one retained full copy, and a partial right
copy, with an exact donor count. Use the positive retained
margin in each run to put enlarged heads back into their original
tested slots. The common `Record.Layout` and the final proof of
Lemma 4.5 still require this connection.

Standalone result: eighteen smoke files and 156 audited declarations;
no `sorryAx` or warning.
