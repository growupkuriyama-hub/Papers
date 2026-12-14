# Checkpoint 80: actual exponent-count CFGs

Target: provisional-final Paper 13 at `eba36a2d71f91c1d87789194d2d67562c5e8165f`.
Only Paper 13 Lean files and correspondence notes change.

## Verified

- Visible edge-decoration lists retain letters, ordered emissions, and
  endpoints. Independent coordinate assignments are coherent because
  every child component occurs once across the entire native rule.
  The forward lift follows the same native parse; erasure restores an
  original parse. This handles crossed/interleaved components.
- The counter has a decidable, finite edge table. Decorated rule
  choices and annotated endpoint tuples have executable finite
  catalogues, with exact inhabitance both ways. The finite product
  has the same evaluation as actual run-annotated trees.
- `exponent_cfg_exact` constructs one finite ordinary CFG per accepting
  boundary of a bounded expression. Its joint count vectors give
  exactly the vectors whose product is accepted by the original MCFG,
  and `exponent_product` identifies the spelled word with the ordered
  product of powers. The proofs never assume unique factorization of
  a literal word. The regression has two different vector/edge
  choices with the same single-letter spelling.

## Next proof (draft only; not used by the verified theorem)

1. Prove effective Parikh for finite ordinary CFGs by using the existing
   finite binary/nullable normalization. Fix a terminal weight vector.
   In a parse with a repeated label on one branch, choose a deepest upper
   endpoint among all repeated-label pairs. Every proper child subtree
   of that node is branchwise repetition-free, hence has height at most
   the number of labels. Cut out the context from that node down to a
   matching descendant, replacing the context by the descendant.
   The removed context has height at most the label count plus one.
   It is a legal single-hole context with the same label at root and
   hole. Literal vectors add, and node count strictly drops.
2. Repeated cuts leave a bounded-height seed tree and a list of bounded
   neutral contexts in reverse insertion order. Such a context can be
   inserted whenever its root label is present. Insertion retains every
   already present label (the original subtree fills the hole) and
   makes the context's labels present. Thus only the order of first
   appearances matters. Enumerate bounded seeds and lists of distinct
   context indices witnessing possible first appearances, and attach
   each context in the list once. Any extra copies of these contexts
   are then legal in any order. This gives a finite union of linear
   sets with the exact weight-vector language; prove both directions.
3. Decide Boolean combination emptiness of those finite unions by
   synchronous LSB-first radix-two automata, or verified Presburger.
   For a linear set, start with its base as a coordinate-wise carry;
   each column nondeterministically guesses generator-coefficient
   bits, subtracts the proposed result bit, and halves only when the
   result is even. Carries are bounded in each coordinate by the
   maximum of its base and sum of generator coordinates. Allow a
   finite zero-result suffix when deciding acceptance at a supplied
   width; this permits hidden coefficient bits beyond that width.
   Then all padded encodings of the same vector agree, and standard
   finite product, determinization, complement and reachability
   operations decide a Boolean nonempty vector. Treat the original
   grammar's separate empty bit directly.

Neither this backend nor the complete decision theorem is claimed here.
