# Independent checks for the binary-spine encodings

These Python and C++ checks were independently implemented by Anthropic's Claude
for the first mock review, not extracted from the proofs. The original review
and its source files remain in Git history and in the review directory.
These are bounded regression checks, not a certificate for arbitrary levels.

- Run `python3 pair_graph_check.py`, `python3 sort2_ctrl.py`,
  `python3 untyped_filter_check.py`, and `python3 witness_sizes.py` from this directory.
- Compile `negimp_check.cpp` and `nand_check.cpp` with a C++17 compiler and `-O2`.
  Run the former as `./negimp_check KIND n` with KIND 0 (negated projection)
  or 1 (implication), at levels 1 through 3; run the latter as
  `./nand_check LEAF` with LEAF 0 or 1 (level one, all tag mirrors and cut depths).
  The NAND check can require several GB of memory. Complement the observer
  values for NOR; reflection supplies the other oriented signatures.
- Saved logs report the tested bounds. The legacy comb checks refer to the
  multi-symbol example archived separately from the shortened manuscript.
- The additional `../fixed-branching/check_local_gadgets.py` checks local
  phase maps and height conditions, not the global cut lemma.
