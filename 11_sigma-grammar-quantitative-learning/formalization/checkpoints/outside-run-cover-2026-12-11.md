# Word-only rebase: removing the forest premise from the representative bound

## Statement and proof

This checks the representative-witness step of Theorem 5.1 of the
[word-only manuscript at b4dc9024](https://github.com/growupkuriyama-hub/Papers/commit/b4dc9024ba3b8c1998ec2101995473e1b417f53a),
at every realized label/type pair in a reduced positive binary CFG
(unit and letter rules permitted, empty rules excluded). The full
evidence theorem is not asserted. The manuscript is not edited.

1. `exists_idempotent_interval`: colour an edge between two cuts by
   the product of the letters between them. A monochromatic ordered
   triangle with successive cuts i, j, k gives an idempotent product:
   the i–k product equals the product of i–j and j–k. An elementary
   induction on the allowed colours guarantees such a triangle:
   remove the first cut, keep a large colour class from its outgoing
   edges, and remove that colour from the allowed set inside the
   class if a triangle was absent. For m colours, a list of length
   at least (m+1)^m suffices. The cuts are strictly separated.
2. `outside_pieceCover_of_pureFibre`: take the first maximal
   constant-letter run together with the first incompatible letter
   as one mixed chunk, then repeat, with a possible pure tail.
   A long list of chunks would have an idempotent interval of their
   values. Its literal factor is mixed, and its type is outside the
   ideal because its whole word is outside. This contradicts purity
   of the relevant idempotent fibre. Thus fewer than (m+1)^m chunks
   occur. A pure run longer than the uniform idempotent exponent r
   belongs to an eligible block letter, since its r-letter prefix
   has outside idempotent type. Other runs can be split into at most
   r singletons. There is a uniform cap (m+1)^m (r+1)+r on the cover.
3. `aligned_outside_representative` uses this cover with the existing
   cut and shortest-derivation theorem. No forest input remains in
   `raw_outside_representative`. Its actual grammar-product,
   suffix restoration and type/distribution transport are unchanged.
4. `all_type_representatives_of_bad_fibres` combines that bound with
   the minimum-ideal shortening and constructs the observer constants
   and minimal ideal before the grammar. Corner units identify the bad
   idempotents. The theorem returns an actual word and its type,
   length bound and full-distribution equalities, not just a bound on
   the number of candidate types.
5. `polynomial_representatives_of_bad_fibres` checks the majorant
   `c * (N + T + 1)^d`. Closure under sums, products, fixed powers,
   maxima and observer-bounded finite sums provides the polynomial.
   Both constants are quantified before the grammar. This does not
   verify the sharper numerical degree stated in the manuscript.

This is an alternate proof of the partition conclusion needed here,
not a theorem about factorization forests for arbitrary morphisms.
Its cap depends on the finite typing, never on the grammar. No extra
axioms, placeholder proof, empty-word convention change, or assumption
of a homomorphic group projection is used.

## Reproduction and remaining work

Build with the pinned Lean 4.19.0 and mathlib. Run `lake build`,
`lake env lean -DwarningAsError=true Audit.lean` and the 27 smoke files.
`CFGOutsideRunSmoke.lean` tests a marker observer, the failure of
fibre purity after adding a second neutral name, and strict cuts from
the finite-colour argument. The existing nonabelian Rees-matrix smoke
checks remain in the suite.

Next: (1) nullable and arbitrary CFG normalization with size/thickness
accounting, (2) exact word-factor reconstruction and transfer to
sample/locking cost, and (3) the separate fixed-alphabet lower-bound
synchronization.
Source, figures and both manuscript PDFs are untouched.

Verified with the pinned toolchain: the full library builds, all 27
smoke files pass under warnings-as-errors, and the axiom audit reports
only Lean's standard `propext`, `Classical.choice` and `Quot.sound`
for the new representative results. No `sorryAx` occurs in the audit.
