# 67: Native query membership and data-driven candidate bounds

Target: fixed manuscript `eba36a2d71f91c1d87789194d2d67562c5e8165f`.
Base: merged PR #545.

- Enumerate actual substrings of the query by two endpoints; their
  set has at most `(l+1)^2` values. Each child component occurs as
  a factor of a parent component, using exact linear nondeletion
  rather than any promise on the target.
- Store a single tuple entry per nonterminal and its component
  substrings. The finite chart recovers an actual native derivation
  for every accepted entry, and every native query derivation
  appears in the chart. This includes unit cycles; the empty
  string is a separate Boolean bit.
- The number of entries is at most `|N|(l+1)^(2f)`. At rank at
  most `R`, the number of rule instances is at most
  `g(l+1)^(2fR)`, yielding the stated polynomial bound on the
  finite pass/rule-test count. These counts do not by themselves
  certify the exact wall-clock cost of evaluating and deduplicating
  the chosen Lean representation.
- A passing test on data of length at most `l) forces every tested
  name/component/context word, and also the rank, to be at most
  `l`. This is uniform without a hidden rank cap. Explicit finite
  name and context inventories include all such choices over an
  allowed word set, with their exact Cartesian bounds.

Next: enumerate checked sparse templates and realize the actual
data-to-rules operators and their evidence sets. Theorem 2.3 remains
partial. No changes to the manuscript, PDFs, or vendored P11.
