# Paper 11: polynomial evidence cost in the original presentation

Manuscript: `ef1b731257bb9bdb37cd103b7308ef0afa2b5b9f`.
Working base: `5c00b96797d63dfda0eb557c444d45017706c5d0` (PR #347).

- The erasure of a retained refinement production is injective when
  supplied with two type slots. The slots need only encode the children:
  a literal uniquely determines the parent type, a unit copies its
  child's type, and a binary rule multiplies its child types.
  Thus the number of typed rules is at most the original rule count
  times the square of the number of types.
- The word-language proof can first remove all unrealized/unreachable
  nonterminals without increasing ordinary thickness. Each surviving
  nonterminal is the head of at least one rule, giving a bound by the
  original presentation size even if declared names are unused.
- For an onto typing satisfying (F), the formalized bound on shortest
  distribution representatives and the exact sample/locking bridge
  give a polynomial in the *original* representation size plus ordinary
  thickness. Explicitly, for `n = presentationSize + T + 2`,
  `m = |S with the fresh empty type|`, and fixed `c,d` chosen before the
  grammar, the bound for both costs is
  `(n*m + n*m^2 + 1) * ((n*m + 1) * (1 + c*n^d))`.
- The input is a finite table of empty, letter, unit and binary rules,
  possibly with unproductive labels. Semantic locking is proved for the
  direct reconstruction learner supplied with a correct Boolean
  membership test; the current checkpoint makes no runtime claim.

Main manuscript files and PDFs unchanged. Theorem B remains partial:
the manuscript's sharper degree, arbitrary right-hand sides, and the
necessity direction remain open in Lean. Proposition 3.4's executable
membership and runtime are also not checked. Next mathematical
priority: audit the fixed-alphabet pushdown/synchronization lower bound
(Lemma 4.1 and Theorem 4.2). Next algorithmic priority: implement and
connect the exact finite word reconstruction and membership chart.
