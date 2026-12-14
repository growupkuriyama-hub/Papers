# Checkpoint 72: exact ordinary characteristic sample and evidence bounds

Manuscript eba36a2d71f91c1d87789194d2d67562c5e8165f; checked base #550.

* Index the finite witness set by the realized nonterminal/type labels,
  one root-test family, and the counted rule table paired with realized
  child vectors. A child tuple tree need not be enumerated or selected by
  the learner. The mother type is determined; no extra target-label/type
  factor occurs in the rule count.
* All recorded words are in the target, and any finite superset contained
  in the target makes the actual compiled grammar generate the entire
  target. Includes the independent empty word bit, by one extra datum.
* At cap r, the count is at most
  (2 |S|^f + max(1,|S|)^(f r)) g + 1. Every positive datum has length at
  most 2T + max(1,r) U. Charge the literal letters of each rule to an
  actual marked successful use, not to a chosen short typed tree.
  Hence the precise length-plus-one cost bound holds with polynomial U.
* On a nonempty target the actual finite learner stabilizes its grammar,
  a semantic lock costs at most twice the sample, and the same finite
  sample forces inclusion into every compatible comparison language.
* Proposition 7.3 semantics, counts and costs are complete. Its total
  multi-module runtime is still separate. Theorem 2.3(b)-(d) at fixed
  rank now has these verified ordinary bounds (not yet the unrestricted
  two-hole result).
* Next: normalize a sparse target's name plan and outer witnesses,
  verify both reduced cap modes and the bounded-regular growth cost,
  then establish the sparse transformation including marked thickness.

Target build and smoke passed; merge only after full standalone audit.
