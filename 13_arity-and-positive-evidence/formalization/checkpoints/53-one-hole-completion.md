# 53. The one-hole sufficient completion bound on the binary CFG interface

Only Paper 13's Lean formalization was changed.

- Inductively split and rejoin realizations of a pattern. For
  each actual independently tested slot in a shortest complete
  word, shortest_completion_slot verifies both of the minima
  needed earlier: no test-preserving actual parse shortening,
  and no distribution-equivalent shorter word of the same
  observer value. It retains exactly the original exterior.
- A positive binary parse with a node-count tie break after
  minimizing yield length cannot repeat a label on its tallest
  path. The exact epsilon-free product annotates each label by
  its entry and exit automaton states; erase and annotate
  preserve the source yield and height.
- exists_one_completion_bound uses the actual epsilon-free
  slot NFA, with q = 1+m(|T|+1) states. Its shortest product parse
  has height at most Nq^2. The proof applies the uniform bound
  in checkpoint 52 to each actual slot in this same parse and
  sums the slot and literal costs. It gives an explicit
  polynomial in m, N and ordinary thickness, with the number
  of distinct image sizes in the exponent.
- nullable_one_completion_bound separately handles an empty
  pattern and eliminates empty rules on an already binary
  grammar. It uses the certified enlarged ordinary thickness
  budget N max(1,τ), without assuming a typed minimum.

The one-hole sufficient direction is verified on those
interfaces, in addition to the several-hole positive good MCFG
interface from checkpoint 38. This is not yet the full
classification. Next: connect normal-form preprocessing for
the manuscript's general presentation, then its one-hole
degree-8 analysis and the evidence/learning and lower-bound
bridges. Retain the distinction between the optional exact
forest constant for width and the proved uniform width.
