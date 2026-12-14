# Checkpoint 99: factorization-forest structure

Target: provisional-final Paper 13 at `eba36a2d71f91c1d87789194d2d67562c5e8165f`.

The optional numerical line in Lemma 5.7 cites the factorization
forest theorem. This checkpoint verifies the ordered-cut,
finite-group and finite-semigroup algebra used by the proof:

- Ordered interval forests admit binary joining, height padding and
  substitution of explicitly formed subtrees at consecutive atomic
  cuts. For a finite cut palette, each colour with a common
  idempotent between equal cuts costs at most three levels. Prefix
  product colours give the unconditional `3|G|` height over groups.
- Finite Green stability follows from positive idempotent powers.
  The H-class of two elements and their product contains an
  idempotent, and that idempotent gives the cancellation required
  to join a homogeneous family of intervals. Repeated cut colours
  share exactly that H-class, including when the cuts expose
  unequal-length or already factored pieces.
- Minimal J-equivalent suffixes split the word right to left into
  a possible strictly higher prefix and blocks whose first letter
  is followed by a strictly higher suffix or by nothing. The
  J-upset partitions exactly into the strictly higher part and its
  current class. Distinct left/right cut classes are disjoint, so
  their summed charge costs at most the full J-class cardinality.

The exact outer numerical height assembly for all finite
semigroups is not asserted here. The primary width theorem already
has its independently checked Ramsey proof, and the optional
cutoff still uses the stated general-height premise. No manuscript,
PDF, sibling directory or immutable vendor snapshot was changed.

Source for the outer proof architecture: M. Kufleitner,
[A Proof of the Factorization Forest Theorem](https://arxiv.org/abs/0710.5130).

Verification: Lean 4.19 warning-as-error build, 94 smoke files,
1401 axiom queries, and all 211 immutable snapshot hashes passed.
