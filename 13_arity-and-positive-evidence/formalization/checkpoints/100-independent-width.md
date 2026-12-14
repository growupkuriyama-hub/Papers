# Checkpoint 100: independent numerical width for at least five types

Target: provisional-final Paper 13 at `eba36a2d71f91c1d87789194d2d67562c5e8165f`.

- A shortest-suffix decomposition becomes a row of concrete cuts.
  An inner induction joins blocks in one J-class with height cost
  at most five times the class cardinality. The outer induction
  charges strictly higher interval forests separately and proves
  a general height estimate of seven times the allowed part of
  the current J-upset. Equal-class cut pools are counted once.
- The positive pair values live in `T × T`, not in a larger
  alphabet of independently adjoined identities. Extend the
  product by one identity for Green stability, but charge only
  positively realized values. They are closed under J-equivalence.
  The resulting height bound for the actual cut row is
  `7*|T|²`, verified without a factorization forest axiom.
- The width argument only needs an idempotent power of the
  single corner element `efe`. The first `|T|` positive powers
  contain one. Select the exponent after detecting the repeated
  before/after colour and apply that many even-block substitutions
  to actual parse spans. This gives `(2|T|)^(7|T|²)`.
  For `|T|≥5`, `(2|T|)^7≤(2|T|!)^3`, so the exact printed
  cutoff follows. A singleton type admits no designated shortening
  under the no-shortening premise.
- The group's exact factor-three assembly is independently checked
  in checkpoint 99. The remaining exact-cutoff cases are
  non-groups of size 2, 3, or 4. This does not affect the already
  verified uniform width lemma.

No manuscript/PDF, sibling source, or immutable vendor snapshot
was changed.

Verification: Lean 4.19 warning-as-error build, 95 smoke files,
1417 axiom queries and all 211 immutable snapshot hashes passed.
