# Checkpoint 07: prefix transport and a polynomial number of states

A reduction of the shorter prefix remains a reduction when the last
letter is appended. A single decreasing move followed by that
contextual reduction is strictly decreasing overall. These are
checked independently of the choice of shorter normalization table.

A base word of length at most c embeds in c positions of a padded
alphabet. For b power pieces, the length-at-most-n bounded codomain
therefore has at most (|A|+1)^(cb) (n+1)^b words. The actual move
oracle certifies that every irreducible prefix belongs to it. Taking
the product with the letter set proves the computable upper bound
`prefixFuel` for the finite set of possible entry-loop states.

Next, implement the finite-fuel loop and prefix table. Prove each
state has an irreducible prefix and is smaller than the previous
state, and use the checked finite-state bound to rule out exhaustion.
One direct fuel proof is to count the states strictly below the
current word: the next current word belongs to that set but
not to the set of words strictly below itself. Proper inclusion of
these finite sets strictly decreases the rank. Then meter scanning the triples, dictionary lookups and per-entry
work. This is not yet a time bound or a complete normalization
algorithm.
