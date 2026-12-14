# Checkpoint 229: use the endpoint average in the full exchange proof

The exact interval and guarded crossing lemmas remain in place.
The old two sweeps in `exchange_bound` are replaced by the revised
manuscript's actual proof:

1. Every r-subset of sites, ordered by its actual indices, has
   a displayed witness with a good triple (three equal prefix types
   in one display give the two consecutive factors).
2. The endpoint pair from checkpoint 225 has enough middle sites
   by integer double counting.
3. The verified crossing bound on those same middle sites gives
   the existing exchange conclusion and numerical envelope.
   The branch `n<r` needs no display.

The new proof removes the sweep and colour-link machinery, without
weakening the declared numeric conclusion. The localized-period
lemma and the full diagonal upper bound inherit this replacement.
The Stage-5 source check also confirms that the compressed crossing
proof, postorder debit, and explicit query-size clause correspond
to existing named Lean results. No source or PDF changes.
