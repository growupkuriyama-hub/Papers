# Checkpoint 09: the current two-occurrence transfer

Target: provisional manuscript at `eba36a2d71f91c1d87789194d2d67562c5e8165f`.
The current Theorem 3.5 no longer uses the earlier three-occurrence,
lexicographically decreasing method. In `P13/PowerTransfer.lean`:

- `move_from_power` derives the same two-hole distribution equivalence
  from an occurrence of any positive power of the loop.
- `transfer_power` checks both directions of
  `z_(i+1) X z_1 ↔ z_(i+2) X z_0` at any exterior context. The
  leading block on the accepted side licenses its own direction;
  the gap is positive although `X` is allowed to be empty.
- Separate lemmas prove preservation of type, length and the count
  of any letter.
- `move_idempotent_powers` verifies all of Lemma 4.3: an occurrence of
  four copies of a word of idempotent type permits a universal
  transfer `A Y A² ↔ A² Y A` for every positive gap.

Theorem 3.5 remains partial. Next: implement the current left-to-right
scan on a list of entries (cut, positive exponent), matching the next
length-`c` key against each entry's `z_1`. A hit returns its own
`z_0` to the head of the suffix and increments only that entry. Prove
suffix length decreases in both branches; derive preservation and the
distinct-key invariant by induction. Then build the fixed regular
expression indexed by distinct ordered keys and a short suffix. Under
length bound `N` count only the exponent of each key, and meter the
actual scan. The old prefix row algorithm is not on the critical path.

Standalone result: nine smoke files and 56 audited declarations;
no `sorryAx` or warning.
