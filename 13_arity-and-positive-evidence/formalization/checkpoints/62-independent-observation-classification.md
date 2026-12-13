# 62: Assemble all four clauses of Theorem 2.4

Target: fixed manuscript `eba36a2d71f91c1d87789194d2d67562c5e8165f`.
Base: merged PR #540.

- `FanOneProjection.cfg_lang`, `cfg_thickness`, and `cfg_size`
  interpret every counted fan-out-one positive native grammar as a
  literal CFG without increasing the counted size or the bound on
  the successful use of any rule. The projection is not assumed
  injective on rule names: every projected rule has an original
  preimage, and actual uses of that preimage provide a witness.
- Going back, `parse_to_forest` matches trees to the original
  variables in the chosen native rule. A variable occurs once and
  every child slot occurs; child slots sharing the same nonterminal
  label are never identified.
- `completion_poly_of_boundary` combines the one-hole bound via
  this projection with the native many-hole annotated parse proof.
  Closure under addition, multiplication and fixed powers shows the
  single uniform monomial bound in `g + T + m + 1`. No rank cap is
  used (the actual rank is bounded by the counted child slots).
- `independent_observation_classification` gives (i)–(iv) in one
  statement, including the exact single-slot testing semantics. The
  separate theorem `independent_observation_failure` gives both
  exponential class growth and the native unique-completion family.
  The previously verified fixed regular representatives are the
  identity on the one-hole outside-ideal language or the explicit
  metered joint reduction at two or more holes.
- `Admitted` includes the conditions on usable rules and labels:
  every rule must have a successful use of weight at most `T`,
  and every label heads a rule. The least positive allowable `T`
  is the manuscript's thickness. The formal equivalence quantifies
  over small Lean types for finite nonterminal names and uses only
  the positive part as in the manuscript.

Next: Theorem 2.3, especially the evidence-relevant deletion
family and the sorted learning/operator bridge. No changes to the
manuscript, PDFs, or vendored P11.
