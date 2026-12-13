# Paper 13: Appendix C.1 and the original CFG degrees

Manuscript: `eba36a2d71f91c1d87789194d2d67562c5e8165f`.

- `diagonal_representative_bound` proves C.1 for every realized
  nonterminal type of a positive binary CFG. Choose a genuine shortest
  same-type parse with height at most N·card(S); use the exact singleton
  test on its whole yield. Decompose it into finitely many bounded
  fringe and fixed-base power pieces. Each positive residue is checked
  in the original parse using the verified diagonal power bound,
  and all replacements compose while preserving type and distribution.
  The resulting length is at most C·N^4·T^3, with C uniform over grammars.
- `diagonal_repThickness_rule_table` transports these representatives
  through positive elimination to the retained typed rule refinement.
  The empty type is a separate, zero-length case.
- `ShortExterior.characteristic` uses independently short untyped
  reaching contexts. It checks acceptance, soundness, and exact
  reconstruction on all larger positive samples; the explicit count
  includes starts, reference data, and rule data. The learner is the
  executable first-repeat word machine. The lock has one extra word and
  uses the same length-plus-one charge. This avoids a second presentation
  size factor in the cost of each datum.
- `OriginalThickness.retained_positive_rule_thickness` takes a marked
  short use of every original rule, not a claim that shortest
  nonempty yields are unchanged by normalization. A selected letter
  is kept while all other branches that can yield empty do so.
- `diagonal_degree_eight` and `diagonal_degree_eight_sum`: for
  nonempty targets of the one-hole word learner on arbitrary finite
  CFGs (literal RHSs including epsilon), the exact cost estimate is
  c·g^5·T_G^3, and in particular c·(g+T_G)^8. Here T_G is the
  floor-one bound on the least successful sentence using each rule.
  `diagonal_degree_eleven` verifies c·(g+tau_G+2)^11 directly using the
  certified ordinary-to-positive thickness normalization. The
  separate sharper comparison T_G≤g·max(1,tau_G) is not used for it.

Theorem 2.3 as a whole is still partial: this finishes the sharp
diagonal CFG upper bound and Appendix C.1, not the several-hole MCFG
evidence operator, all directions, or the later decision results.
