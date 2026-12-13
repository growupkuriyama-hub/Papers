# Checkpoint 13: one free exponent per key

The provisional final Theorem 3.5 uses (c=3+|A||S|^2) and
(k=|A|^c). The previous certified bound used degree (3k+1);
this checkpoint certifies degree (k).

`normalize_one_power` takes the actual scan's distinct full keys
and pads the at-most-`k` blocks with neutral empty slots. Each slot
has three short words and one free exponent; the remaining suffix
is also short. These short words constitute a finite skeleton.
`one_power_card` encodes the exponents in `Fin (N+1)` for every
word of length at most `N`. When the repeated word is empty, use
exponent zero instead; otherwise the exponent is at most the
total spelled length. This avoids a false bound on the exponents
of padded slots or any injection claim about expansions.

`one_power_regular` gives the exact regular expression for this
coding language. `normalize_sharp_growth` combines it with the
actual scan, all semantic invariants and the bound
`Nat.card (Skeleton A c k) * (N+1)^k`. The finite coefficient is
for a slightly larger skeleton language, not a claim about the
manuscript's exact enumeration of distinct ordered keys and tails.
The previous independently checked (3k+1) factor bound is retained.

The only remaining clause of Theorem 3.5 is an explicit polynomial
cost model for the implementation. Count the actual suffix
traversals and concatenations, key comparisons, fixed-length cut
selection, and output expansion. Distinguish the iteration bound
(already used for totality) from the work per iteration. Do not
infer implementation complexity from codomain cardinality.

Standalone result: eleven smoke files and 77 audited declarations;
no `sorryAx` or warning.
