# Lean checkpoint: Contraction and adding representatives

- **Lemma 2.5 PROVED**. An explicit arbitrary-RHS derivation forest
  separates the child forest from siblings. Every admissible derivation
  minimizing length and then node count has no repeated
  (nonterminal, yield type) on a branch. If a branch repeats such a
  pair, the strict descendant can replace its ancestor, retaining the
  original type, not increasing length, and strictly decreasing nodes.
  Both minima exist if the original parser has any admissible derivation
  at the stated nonterminal. Null and unit productions are allowed.
- **Lemma 2.6 PROVED**. Add literal rules at their corresponding old
  nonterminals. Induction restores an old derivation of the same type
  and full two-sided syntactic distribution for every new yield.
  Thus the language and all realized pairs are unchanged. The formal
  safety hypothesis records a single old yield realizing the
  representative's type and distribution; that follows directly from
  being a positive representative of a retained pair. No reduction
  assumption is otherwise used.
- Regression cases: a nullable unit cycle is rejected by the branch
  predicate; repeated sibling keys are accepted; a genuinely new
  local literal yield does not change the initial language.
- Still open in the current coverage: the transition-list complexity
  in Proposition 6.3 and the companion-specific transfer of Corollary 7.1.
  No manuscript, PDF, or other paper was changed.
