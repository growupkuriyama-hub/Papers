# Checkpoint 74: exact finite sparse grammar and forward replay

Manuscript eba36a2d71f91c1d87789194d2d67562c5e8165f; checked base #552.

* Compile the tagged rows to actual positive linear MCFG templates.
  The old slots and one new arity-one child per block are disjoint,
  old component order is kept, and adjacent new variables have different
  owners. Decoding a row (and decoding its actual output under the
  intended block arguments) gives precisely the old row.
* Construct the finite counted native presentation. Each auxiliary
  namespace is owned by an exact old rule and exact block occurrence.
  Goodness and sparsity hold, fan-out does not grow, and the cap is
  max(2,r+fr+f). All labels have at least one rule when the original did.
  The actual new counted size is at most 14g.
* Inside the assembled grammar, the canonical block helper tree evaluates
  to the original literal block. Each original tree is transported to an
  actual assembled tree with exactly the same tuple. Thus the old
  language is contained in the new one.
* Next: prove the converse via a per-node invariant (an auxiliary yielded
  tuple is the fixed block word, an old label yields a genuine old tree).
  Also show each old marked occurrence and each block program
  sub-occurrence is carried by a successful old witness replay, so that
  marked rule thickness does not grow. Only then join the arbitrary-rank
  positive evidence theorem to the verified reduced operator. The
  fixed-cap end-to-end time proof is still separate.

Target build and smoke passed; standalone public aggregate audit
required before merging. Manuscript/PDF/vendor untouched.
