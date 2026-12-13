# Checkpoint 21: residue comparison and collection primitives

- A common layout is an explicit finite sequence of fixed letters
  and residue positions around the headed powers. Every internal
  gap is a nonempty token list whose tokens render to positive words.
  Substituting normalized residues preserves both word membership
  and length. The normalization uses the product of the substitution
  and observation typings.
- All positive powers of a block of idempotent type have the same
  type. If the two head tuples occur in the original shortest word
  within the tested slots, the common normalized record gives a
  shared accepting context for them. Lemma 4.1 then gives equal total
  head lengths. Hence the gathered words have equal remaining
  length, so they also have equal savings if collection preserved
  total length. The nested equal-insertion cover consequence is
  checked separately as equality of finite sets.
- An original occurrence of the fourth power licenses collection
  of any specified number of full copies across a positive gap.
  Gathering in order from a list of donors preserves membership
  and total length. One positive retained prefix suffices even
  if a later fragment is empty; every donor retains at least one
  full copy. If a run has at least five more copies than the number
  moved, the enlarged head fits in the original run with a margin
  of four original copies.
- Counting: if each saving is assigned a record of (d) normalized
  residues of length at most (P), and equal records force equal
  savings, the count uses only those (d) coordinates and the
  exact one-power growth estimate of Theorem 3.5.

The code includes a two-donor regression (with a later empty
fragment) and a two-head layout with one residue forming the gap.
This is **not** the full geometric proof of Lemma 4.5. A subsequent
checkpoint must build the actual layout from the disjoint positions
of resets in the original marked word, transport each enlarged
head back into its original slot, and bound the number of surviving
stretches and the total residual length when children interleave.
Only then apply the counting bound to all postorder stages and
finish the multi-slot polynomial estimate.

Standalone result: seventeen smoke files and 146 audited declarations;
no `sorryAx` or warning.
