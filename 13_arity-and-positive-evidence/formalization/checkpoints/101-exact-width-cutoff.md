# Checkpoint 101: exact printed width cutoff, all finite typings

Target: provisional-final Paper 13 at `eba36a2d71f91c1d87789194d2d67562c5e8165f`.

`safe_width_printed_cutoff` checks the exact numerical line of
Lemma 5.7, `(2*|T|!)^(3*|T|²)`, independently of the cited
general factorization-forest height theorem.

- In a singleton H-class, all equal-colour gaps can be joined in
  one node, even if the original semigroup is not a group. Thus
  one J-class costs four per element; the singleton J-class avoids
  a separate palette join. The outer proof charges at most five per
  positive pair value, without charging a fresh identity.
- Write `x=efe`. If no positive power with exponent smaller than
  `|T|` is idempotent, the first `|T|` positive powers are distinct
  (a repeated pair would give a smaller exponent). They enumerate
  the whole semigroup, including `e`. Since `e` is idempotent, it
  occurs only at the final position. These powers supply the
  inverse of each element, with a group structure that preserves
  the original multiplication exactly.
- Sizes two through four therefore split into the group case
  (use the exact factor-three group forest) and a shorter corner
  exponent at most `|T|-1`. The latter gives
  `(2*(|T|-1))^(5*|T|²)`, within the printed number in all three
  cases. The direct singleton argument and the large-size
  comparison from checkpoint 100 handle all other cases.
- The witness is a real shortening on the positive parse with
  both exteriors unchanged. The group shortcut has no semantic
  assumption on the grammar.

No manuscript/PDF, sibling directory, or immutable vendor
snapshot was changed.

Verification: Lean 4.19 warning-as-error build, 96 smoke files,
1428 axiom queries and all 211 immutable snapshot hashes passed.
