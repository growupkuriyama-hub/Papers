# Lean checkpoint: Proposition 6.2 complete

- Verified the practical input interface in
  `Cayley.tableDecision_letter_input`: only multiplication, letter images,
  and the enumerable input states and letters are needed. The theorem
  assumes an onto typing, as in the manuscript. It does not assume
  membership in the minimal ideal is available as an oracle.
- The product of all old states belongs to the minimal ideal; membership
  is exactly belonging to its two-sided principal ideal with the fresh
  identity available on both sides. The code tests two finite lists.
- A path search stores at most one name per vertex, copying a known
  suffix when a new source can reach it in one step. The finite search
  is sound and complete for its depth budget. The complete sets of
  short prefix and suffix words therefore implement the abstract tests
  from the previous checkpoint, without enumerating all short words.
- The word test performs literal letter comparisons on the two
  concatenations; a proof-level primitive root is not part of the program.
  The exact two-word bound remains `2 * |S|` (the reference name actually
  has length at most `|S|`).
- `Cayley.tableDecision_polynomial` checks `200*(n+a+2)^5` elementary work
  with `n` table states and `a` explicit letters, including linear scans,
  word copies/comparisons and unit-cost multiplication-table lookups.
  This is a conservative reference bound, not a benchmark nor a bit-time
  claim for arbitrary implementations of equality and multiplication.
- Regression controls: one and two neutral names in the same semigroup,
  reordered input, and depth 2 versus depth 3 on a three-edge path.
- Remaining diagnostics: the near-linear transition-input SCC algorithm
  and NL-completeness are separate from this table-input result.
- Active English/Japanese sources, PDFs, and other papers untouched.
