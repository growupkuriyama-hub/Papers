# 50. Shortening on homogeneous safe-ideal blocks (Lemma 5.7)

Only Paper 13's Lean formalization was changed.

- factorial_idempotent uses |T| positive powers, excluding the
  adjoined identity from the pigeonhole codomain, and proves
  the precise uniform exponent |T|!.
- ordered_homogeneous proves ordered finite Ramsey by selecting
  successive outgoing stars and keeping one row colour. This
  produces a finite bound in the number of colours, not the
  sharper optional bound from the factorization forest.
- ShortBlock.join concatenates real, adjacent source changes,
  retaining strict shortening and multiplying both colours.
  ShortChain.replay independently replays the even blocks,
  at their original offsets, and proves strict shortening.
- replay_type_odd reads this very replacement as e(fe)^m.
  factorial_alternating_safe identifies it with (efe)^m, a
  lower or equal idempotent. No test from C can distinguish
  that change in the given exterior when e is safe.
  shortening_from_safe_chain returns the actual parse change.

Next: group arbitrary disjoint strict shortenings into source
intervals from one marked start to the next. The full colour
of an interval between any two original cuts is the product
of the constituent adjacent colours in order. Pull out a
Ramsey chain, use at least three cuts to see both colours
are idempotent, and use the first designated factor of every
block to prove e is in the safe ideal. Add the unchanged
parts of the original slot at both sides and contradict its
shortening minimality. Prove the optional sharper numerical
cutoff separately; retain the distinction between them.
