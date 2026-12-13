# 38. Independent completions for two or more permitted holes

Target: the several-hole direction (i) → (iii) of Theorem 2.4 in the
pinned manuscript. Only Lean, regression, and coverage files changed.

- `SlotNFA.accepts_iff_realizes`: one letter is consumed at every
  transition; finishing an atom enters the next atom at its initial
  state. Slots use a fresh identity distinct from every semigroup
  element and therefore cannot accept without a letter. Consecutive
  slots have independent accumulated values and test predicates.
- `SlotNFA.card_state`: precisely 1 + m (|V| + 1) states for m atoms.
  A literal is allowed the same state budget as a slot, so some states
  may be unreachable. No epsilon-elimination size argument is needed.
- `shortest_parse_height`: choose a parse of the same shortest word
  with fewest nodes; relate accepting automaton paths to actual
  annotated grammar trees, and use the checked maximum-depth route.
- `shortest_multi_completion_bound`: combine separate normalization
  of each slot, minimal-node annotation, and Equation (B) for the same
  normalized word. The bound is explicit in nonterminal count, maximum
  rule rank, ordinary thickness, and pattern size. All exponents depend
  only on the fixed finite parameters and fan-out, not the rule rank.
- `exists_multi_completion_bound`: pick the common power from the two
  typings and then use the bound for all feasible patterns of every
  positive good grammar on the specified finite nonterminals. The
  proof does not assume the condition on exposed idempotents in this
  branch. No claim of a polynomial-time completion algorithm is made.

The test uses adjacent slots with opposite Boolean requirements,
checks the exact state count, and rejects the empty word even for a
slot admitting every semigroup value. The theorem applies after the
paper's good normal form, with ordinary successful-rule thickness.
The size parameter controls nonterminal count and rank in the paper;
no exact input length theorem for a grammar encoding is asserted.

Next: the one-hole branch (especially the constant-image return,
distinct powers, and crossing lemmas), the standalone normal-form
conversion, and then the remaining theorem directions and later
sections. The complete Theorem 2.4 and the full paper are not certified.
