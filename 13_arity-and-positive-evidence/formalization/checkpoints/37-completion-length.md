# 37. Whole-word length bound (B)

Target: the end of Section 4 (following Lemma 4.5) in the pinned
Paper 13 source. No source manuscript or PDF was changed.

- `TreeFrame.intoChild_plug`, `TreeFrame.comp_address`, and
  `TreeFrame.height_le_plug` descend through the actual shortest
  derivation, keeping the whole word and production origins fixed.
- `markedBelow_children` shows that the marked descendant sets of
  different children are disjoint, and none includes the marked
  parent. This is an address argument, not an assumption about
  contiguity of the interleaved components.
- `Tree.weight_by_marks` charges a marked node at most one local
  literal budget and reserves space for at most its rule rank many
  unmarked child subtrees. Induction charges a disjoint set of marks
  for every marked child. No assumption of equal component lengths
  or preselected maximal subtrees is used.
- `completion_length_bound` uses the actual origin marks and the
  previous unmarked-subtree bound, uniformly increased to the
  maximum fan-out. It gives M_mk * H * T * (1 + r_G * C_rec)
  for the complete word. The start symbol has one component and
  the ordinary short-use thickness bound supplies both rule costs
  and reset debit bounds. This is not yet the full Theorem 2.4.
- The crossing-child regression includes multiple marks written by
  the same child, marks in both children, and an unmarked child
  whose intervals enclose another child's mark. The separate
  equal-coverage remark of Lemma 4.5 is not used here.

Next: construct the epsilon-free slot-pattern automaton with linear
state count, and obtain the annotated height bound for a concrete
minimal-node parse of the normalized shortest word. Then combine
the bounds in the several-slot part of Theorem 2.4.
