# 51. Safe-ideal width bound and the initial decomposition cuts

Only Paper 13's Lean formalization was changed.

- Every arbitrary disjoint shortenable factor is padded to the
  next start by unchanged source material. The resulting tape
  has genuine grammar changes, and the old colour remains safe.
- Colours between arbitrary marked cuts multiply over every
  skipped block. A homogeneous Ramsey chain yields one old
  idempotent by three-cut multiplicativity, and both colours
  are actual positive values. The associated literal original
  slot and its edited slot have identical exteriors. The
  strictly shorter edit keeps the independent test.
- safe_width_bound proves the whole uniform bound of Lemma 5.7.
  The constant is the elementary ordered-Ramsey budget, not the
  sharper factorization-forest constant printed separately in
  the manuscript. The latter is still unverified.
- A single genuine subtree longer than the ordinary minimum
  provides a designated factor by one same-label graft.
- For Lemma 5.8, a well-founded greedy scan chooses the
  shortest safe prefix beyond the ordinary cover threshold.
  Its list of removed factors is a real disjoint family of
  strict shortenings, so count_bound bounds their number.

Next: verify Lemma 3.3(c) with a finite list of bases from
nonempty prefixes of one fixed witness per exposed fibre.
Commutation gives a common root, and factors of its powers
split into two bounded fragments and a whole power. The
greedy cuts in 5.8 leave exactly the short or outside-ideal
factors to which that splitting applies. Separate out
simultaneous idempotent powers and positive period residues,
then close the one-hole completion argument. The optional
sharper width cutoff is not an assumption in any of this.
