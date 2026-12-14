# Checkpoint 169: audit Lemma 2.4's newly printed trim definition

Source `86e202a2` (PR #652). No manuscript files were changed.

- A rank-zero rule (S_0	o a) with a second, unused declared
  nonterminal (A) gives a good grammar with a successful start tree.
  Every rule occurs in a successful tree. Nevertheless there is no
  derivation tree at (A); the minimum in the printed definition of
  (	au) over its yields is undefined.
- `rule_trim_does_not_imply_productive` and `no_short_plan` verify
  this counterexample on the same positive MCFG tree model used by
  the main formalization.
- With the earlier hypothesis that every nonterminal *also* occurs
  in a successful tree, all labels are productive and ordinary
  shortest plans exist. The two quantitative directions of Lemma
  2.4(b), (	aule Tle |G|(1+	au)), are checked with that
  hypothesis, without a non-adjacency assumption.
- This audit neither changes the printed trim definition nor claims
  all of Lemma 2.4. Its interval statement and contexts still need
  exact statement-level alignment, and the manuscript fix belongs
  to a separately authorized edit.

The current diagnostic and source-emission work is independent of
this new Section 2 lemma.
