# Lean checkpoint: Corollary 7.1 and final numbered coverage

Source for the companion: the author's
[arXiv:1409.6247v5, Section 4.1](https://arxiv.org/html/1409.6247v5#S4.SS1).
The fresh-start epsilon rule and all four families B/U/L/S are checked
against that version, whose evidence size convention charges |w|+1.

- **PROVED**: `Companion.recGrammar` uses raw positive factor names,
  positive concatenation, context-witnessed literal unit productions,
  single-letter production rules, and the dedicated initial nonterminal.
  This is the companion's grammar, not an alias for the quotient operator.
- **PROVED**: `companion_lang` gives equality of generated **languages**
  on every finite sample, without requiring substitutability, consistency
  of the sample with a target, or equality of the two grammars. Empty
  factors in the raw table cannot mix with the old identity type; a split
  with an empty side can be erased from a positive derivation. Epsilon is
  generated from the companion's start exactly when epsilon is a datum.
- **PROVED**: `characteristic_iff` transfers the identical finite sample
  in both directions. Under (F) the checked upper bound keeps its degree
  `3*d_s+4` in `|G|+T+2` for the original arbitrary CFG with thickness
  bounded by T. Conversely the already verified same-alphabet lower
  bound applies to this set-driven operator. Changing raw total length
  to the lower-bound charge max(1, |w|) costs at most one on a finite set,
  so both the raw and encoded conventions give the same iff.
- **PROVED**: the verified first-repeat learner can reuse the same
  sample and be interpreted using the companion's grammar; the lock's
  cost is the sample plus its cheapest datum. No result for the different
  conservative learner in the companion's Section 4.2 is asserted.
- This is an alternative proof of Corollary 7.1. The manuscript's proof
  uses the companion's canonical witnesses and typed-thickness theorem;
  we do not assume those results as Lean axioms. No manuscript, PDF or
  other paper was edited.
- Regression covers a genuine new yield using the literal shared-context
  unit rule, rejects spurious epsilon for positive samples with an old
  identity type, and includes epsilon when it is observed.
- All 17 numbered manuscript results have now been checked on the stated
  paper-local interfaces. This does not re-formalize the standard
  complexity-class background of Proposition 6.3.
