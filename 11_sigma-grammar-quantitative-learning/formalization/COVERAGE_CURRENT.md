# Current statement coverage

Manuscript baseline for this check: [main `04c88e10`](https://github.com/growupkuriyama-hub/Papers/commit/04c88e10e87bd482d3990a60c75df2bdca703a60).
The English main file has Git blob `9de2c0c82ed5eaec5f7eef3c6cda95eb286adc3a`;
the [source inventory](checkpoints/fixed-typing-sources.txt) pins the included sections.

**9/24 proof-bearing numbered results** are checked on their recorded
models/interfaces in the current manuscript. Definitions, examples, the
unnumbered summary theorem and partial proofs are not counted. The former
rank-zero DAG proposition is no longer an active statement. Its verification
is retained; it is still part of the historical **7/30** count
[at PR #277](https://github.com/growupkuriyama-hub/Papers/blob/a681494036e16a498bb12d54bb0495ea099ab830/11_sigma-grammar-quantitative-learning/formalization/COVERAGE_CURRENT.md).
See [earlier coverage](COVERAGE.md) for the original interfaces.

| Result | Manuscript label | Status |
|---|---|---|
| Theorem 2.4 | `thm:shorten` | NOT CHECKED |
| Lemma 3.2 | `lem:distcong` | CHECKED — `P11.distribution_congruence` |
| Proposition 3.4 | `prop:sound` | CHECKED — `P11.reconstruction_sound_mono` |
| Theorem 3.5 | `thm:charsample` | CHECKED with finite decomposition covers — `P11.Grammar.characteristic_bound_original` |
| Proposition 3.7 | `prop:text-learner` | CHECKED with executable covers — `P11.CoverFamily.ExecutableCovers.textLearner_min_cost` |
| Lemma 3.8 | `lem:output-fibre` | CHECKED — `P11.output_fibre_exclusion` |
| Proposition 3.9 | `prop:exp-ceiling` | NOT CHECKED |
| Proposition 4.2 | `prop:lift-minimal` | CHECKED — `terminal_lift_factor`, `terminal_lift_thickness` |
| Proposition 4.3 | `prop:poly-updates` | PARTIAL — application enumeration and chart bounds; full update time open |
| Lemma 4.4 | `lem:pattern` | NOT CHECKED |
| Proposition 4.5 | `prop:pair-graph` | NOT CHECKED |
| Lemma 4.6 | `lem:long-products` | NOT CHECKED |
| Lemma 4.7 | `lem:lift-path` | NOT CHECKED |
| Theorem 4.8 | `thm:dichotomy` | NOT CHECKED |
| Proposition 5.1 | `prop:unary-equivalence` | NOT CHECKED |
| Lemma 6.1 | `lem:word` | NOT CHECKED |
| Theorem 6.2 | `thm:fibre-lower` | NOT CHECKED |
| Theorem 7.1 | `thm:fibre-upper` | PARTIAL — uniform raw all-type representatives on reduced positive binary CFGs given bounded factorization prefixes; normalization and final evidence assembly remain |
| Lemma 7.2 | `lem:fibre-sentinels` | CHECKED on positive binary CFGs — `P11.FixedTyping.BinaryCFG.many_sentinels` |
| Corollary 7.3 | `cor:fibre-isolated` | CHECKED on the same interface — `P11.FixedTyping.BinaryCFG.isolated_representative` |
| Proposition 7.4 | `prop:minimum-reduction` | CHECKED on positive binary CFGs — `BinaryCFG.LiteralExtension.minimum_reduction` |
| Corollary 7.5 | `cor:tcs1-operator` | NOT CHECKED — new word-reconstruction transfer (PR #324) |
| Proposition 7.6 | `prop:fibre-test` | NOT CHECKED |
| Theorem 8.1 | `thm:extension` | NOT CHECKED |

## Algebraic reduction for the current all-finite-semigroup theorem

- `P11.FixedTyping.Corner` constructs the actual local monoid at an
  idempotent of the ambient semigroup.
- `P11.FixedTyping.corner_interleaved_mem_ideal` proves the uniform
  threshold `card S + 1` for arbitrarily interleaved nonunit factors.
  It applies to any two-sided ideal outside which idempotent fibres
  commute. The repeated prefix absorbs a nonidentity idempotent power;
  hence the proof does not need a Rees quotient or a global group coordinate.
- `P11.FixedTyping.MinimalIdeal.allUnits_corner_iff` proves the exact
  identification of bad idempotents with those outside the minimal
  ideal. `exists_of_finite` also constructs such an ideal in every
  finite nonempty semigroup. The corner result uses the least-ideal
  property and finiteness,
  including the one-element minimal ideal. It does not invoke Rees
  coordinates or assume any group structure on the ambient semigroup.
- `P11.FixedTyping.aligned_power_in_fibre` proves that the aligned
  positive names of a commutative fibre are powers of a chosen
  fixed-length name. Equal-length names are unique.
  `commFibre_of_injective_expansion` transports the fibre condition
  along a compatible injective alphabet/block expansion.
- `P11.FixedTyping.guardedRaw_mem_minimal` combines the threshold,
  the nonunit guard test, and the raw product. The disjoint factorization
  is supplied as a list; its gaps may be empty. The only exterior
  condition is the stated identity `e*t*e=t`.
- `P11.FixedTyping.MinimalIdeal.exists_neutral_anchored_interval`
  verifies the nonempty interval of shortened gaps directly in the raw
  type semigroup. Empty gaps use the fresh identity; between identical
  idempotent sentinels the raw product is the product of the capped gap
  types. `card_units_corner` identifies the group and corner
  cardinalities at a minimal-ideal idempotent. Equality to the pure interval follows from
  `anchoredProduct_of_pure`. The negative regression in
  `FixedTypingSmoke.lean` computes a nonrectangular Rees product:
  one change fails to preserve the anchor type; two restore it.
- `P11.FixedTyping.witnessedCommute_gcd` verifies the Euclidean
  reduction of witnessed commuting distances.
  `WordDist.pure_gap_collapse` verifies the one-gap literal identity.
  `period_set`, `accepted_iff_period`, and
  `letter_period_of_word_period` verify the exact singleton/residue-class
  test and its implication for positive pure powers. The context
  witnesses are explicit; no cancellation of observer types is used.
- `P11.FixedTyping.isolated_mixed_mem_minimal` checks the local algebra
  of Corollary 7.3; it does not replace the invocation of Lemma 7.2.
- The previous rectangular-group coordinate extension and old splice
  statement are retained as independently verified results. They are
  not the proof of the present representative bound.

## Earlier fixed-typing checkpoint

- `P11.FixedTyping.commute_iff_common_power`: a pair of literal free
  words commutes exactly when it consists of powers of a common word.
  The empty word is allowed in this lemma, and is excluded explicitly
  by `PosWord` when evaluating a typing. This lemma does not yet package
  a primitive root or the single-root theorem for a whole fibre.
- `P11.FixedTyping.idempotent_eq_of_absorption`: for a surjective typing
  from positive words to a semigroup, if the fibre over the idempotent
  (f) is commutative and (fe=f) for an idempotent (e), then (f=e).
  The proof cancels literal words only. It does not cancel in the target
  semigroup or assume that it has a unit.
- `P11.FixedTyping.RectangularIdeal.existsUnique_extend`: the group
  coordinate extends uniquely from any nonempty two-sided rectangular-group
  ideal to a semigroup homomorphism. The proof uses a single sandwich anchor
  and gives the coordinate-extending map used in the algebraic reduction.
- `P11.FixedTyping.prod_eq_zero_of_long_nilpotent`: in a finite monoid with
  zero, the nonempty-prefix collision bounds the length of nonzero products
  from a multiplicatively closed family of elements with a zero power.
  The current guarded threshold instead uses the direct corner argument
  above, without constructing a local quotient.
- `P11.FixedTyping.exists_prefixSplice_preserving_product`: for a finite
  group, sufficiently many aligned original/alternative multipliers guarantee
  a nonempty replacement interval preserving the overall product. The group
  need not be abelian. This is a more general group splice lemma; the current argument uses
  identical idempotent anchors and compares against neutral pure gaps.
## Positive binary CFG checkpoint

- `BinaryCFG.Parse` records actual derivations with terminal, unit and
  binary productions, and no empty yield.
- `Mark.compile_original` and `Mark.compile_selected` recover the original
  derivation and its selected antichain in left-to-right order. Adjacent
  seed positions are permitted and retain an empty gap.
- `Plan.replay_yield` and `word_mem_lang` verify that installing the
  sentinels and changing any independently selected set of gaps produces
  a valid derivation of the predicted literal word.
- `Mark.gap_short_bound` supplies the bound `2 * height * T` for **each**
  internal gap, using ordinary (untyped) short yields at its hanging
  subtrees. The compiler never replaces a selected occurrence while
  shortening a gap.
- `ParseContext.plug_yield` proves the exact literal reaching
  context for a marked subderivation that need not be initial.
  `Plan.neutral_interval_same_distribution` then gives a nonempty
  interval whose original and shortened anchored words are accepted
  in that same exterior, have the same raw type, and hence have
  equal distributions in the full language. The code uses a fresh
  identity on the empty word via `extendTyping`.
- `Mark.exists_short_code` combines the grammar, group and pure-gap
  collapse arguments. Given the selected same-label sentinel
  occurrences and the witnessed pure-gap identities, it produces
  the short literal code, its bound, and its equality of distribution
  with the canonical power whose exponent is the sum of the pure
  gap widths plus the common seed-length parameter per gap.
- `Parse.PureBest.height_le_card` proves the height bound by
  selecting a shortest pure word and minimizing nodes among ties.
  Unit rules cannot produce spurious repeats on a tallest path.
  `ParseContext.best_focus` gives the same optimality in every
  subderivation, yielding the manuscript's `2 * N * T` gap bound.
- `Parse.seedCount_density` proves the length bound in terms of
  the number of minimal marks. `Parse.exists_minimal_marks`
  realizes that integer as an actual nonoverlapping set of parse
  occurrences. `Parse.no_super_layer_bound` checks the two nested
  macro/super thresholds, and `Parse.base_seed_alternative` checks
  the initial [2,2T] bound and the existence of a nonpure short
  alternative at each base seed. The next checkpoint verifies the
  two subsequent layers as actual derivations.
- The shared-seed checkpoint below continues from these local
  results. The full representative bound is not yet verified.

## Shared-seed checkpoint

- `Plan.replaySeeds_yield` supports independent choices of original
  or alternative derivations at selected seed positions.
- `Mark.exists_amplified_seed` constructs the same-label amplification
  from ordinary short macro alternatives satisfying the required type
  properties. A single literal replacement is copied the chosen number
  of times; `Mark.replaceFirst_type` checks the exact power.
- `exists_uniform_semigroup_power` gives a positive exponent depending
  only on the fixed finite semigroup. No choice of Rees coordinates is
  needed. Pure-best parses of a common label have equal yield lengths,
  so reusing a replacement never requires structural equality of parses.

- `Layout.alternate_guards` checks the literal guard factorization,
  including empty physical gaps: an unchanged seed of length at
  least two supplies different guards on its two sides.
- `Parse.exists_macro_seed` builds a fixed-size macro alternative
  directly from the base marks under the manuscript's guarded
  threshold hypothesis. `Parse.exists_super_seed` then builds the
  short idempotent sentinel at the super-seed threshold, not merely
  its raw type.

- `Parse.exists_dense_shared_sentinels` verifies the quantitative
  dense shared-sentinel claim: once the original word is larger
  than 2P, it supplies at least three disjoint occurrences, one
  common literal sentinel of length at most 2U, one common original
  pure length, and the bound `n ≤ m*P`. The construction reuses
  a single replacement at sites whose nonterminal matches; it
  does not need the original parse shapes to be identical. The
  uniform exponent and the guarded-threshold hypothesis are explicit.

- `Mark.retain_pair` extracts any two occurrences in the selected
  order, retaining their original parse and their replacements.
  `SharedSentinels.pair_witnesses` builds three actual derivations in
  one reaching context: install the first, install the second, or
  install both. This gives the witnessed commuting distance and
  the double-anchor collapse, without cancellation in the observer.
- `Mark.compile_locations` equates the cursor over the old literal
  layout to physical parse addresses, and `retain_located_pair`
  preserves those addresses even across skipped occurrences.
  `SharedSentinels.spacing_witnesses` constructs the shortest
  distance (`d₀ < 2P`), the positive gcd witness of all distances,
  and the pure-gap collapse at the shortest pair.
- `canonical_shift` and `canonical_acceptance_test` verify the
  two-remainder shift on accepted words and the exact singleton
  or residue-class test. `shorten_pure_power` uses the derived
  positive period to get a positive representative of length at
  most that period. The full grammar and scale assembly is
  linked in the completion checkpoint below.

- `SharedSentinels.canonical_window` constructs the accepted
  canonical word in the original CFG language at an actual
  minimum-distance pair. The shifted exterior length is less
  than the supplied reaching-context length plus `2*d`, and
  its value is within `2*d` below the original yield length.
  The double-anchor identities and exact acceptance test are
  included, rather than supplied as assumptions.

- `Grid.count_bad_levels` proves the integer form of the
  factor-of-two loss per bad level. The density gives
  `2^(number of bad levels) ≤ B*P` with the stated covering scale.
  `SharedSentinels.good_mark_subset` returns `h+2` actual
  nonoverlapping marked occurrences in a good scale, with the
  prescribed lower and upper bounds on their distances.
- `CodePiece.normalize` combines admissible codes and pure pieces
  without requiring unique decoding; `permutations_accepted`
  gives acceptance of every permutation at the target total
  value, provided the fixed filler and pieces are supplied.
- `CodeWeights.selectedSum_injective` checks the uniqueness of
  code-index subsets with superincreasing weights; the factor-two
  criterion and the short modular-difference check are also
  verified. This does not bound the number of interchange records.

## Short codes at all occupied scales

- `Layout.interval_weight_mem` verifies that the sum of the old
  gap widths plus the common seed width per gap is an exact
  endpoint distance. This is an identity in the original
  parse, including when intervening candidate marks were dropped.
- `SharedSentinels.exists_codes_at_good_scales` constructs an
  actual short literal code at each good level, from a
  group-neutral interval. It proves the value band
  `B^i + d₀ ≤ V < B^(i+1) + d₀`, divisibility by the distance gcd,
  distributional equivalence with the canonical word, and the
  expanded-length bound with the local-group cardinal.

- `CodePiece.exists_greedy_filler` realizes each greedy quotient
  as copies of the corresponding literal code and the final
  remainder as one pure block. The value is exact, and the
  length bound uses the actual word lengths.
- `Grid.exists_grid_filler` obtains the head, adjacent-ratio
  and tail bounds from the descending order of all good
  levels. With `bad` bad levels the maximum quotient is at
  most `B^(bad+2)+d₀`, and the last remainder is below
  `B^(bad+1)+d₀`.

- `SharedSentinels.exists_filled_permutations` uses the same
  witnessed shortest distance for both the scale codes and
  the canonical acceptance window. It builds one common
  filler, with an exact total value, and checks acceptance
  of every ordering of the selected pieces.
- `SharedSentinels.exists_cover_and_bad_bound` obtains a grid
  depth no greater than the number of nonterminals.
  `Grid.padding_polynomial_bound` turns the integer bad-level
  bound into a polynomial physical-length bound for fixed B.
- `Grid.select_interval_parity` checks the finite cardinality
  inequality for the retained parity, and
  `Grid.parity_values_superincreasing` shows their common total
  is below the stated cap.
- `Parse.balanced_interchange_cut` locates an actual subtree
  carrying more than one third and at most two thirds of the
  marked code starts. `CanonicalWindow.inside_masks_agree`
  turns acceptance at the value of a valid splice into equality
  of the inside code indices. The separate literal reconstruction
  theorem discharges that premise in the final count.
- `Interchange.record_count` proves the integer binomial lower
  bound for the number of records, conditional on the literal
  record's inside-set and consecutive-slot guarantees.
  `Interchange.quarter_choose_exponential` gives the exponential
  numerator for the quarter-size cut bound.

See the [completed interchange and representative proof](checkpoints/many-sentinels-2026-12-09.md).
The [slice and suffix-split checkpoint](checkpoints/block-slices-2026-12-09.md)
checks the fixed-transducer products and their ordinary thickness.
The [outside-type checkpoint](checkpoints/outside-type-bounds-2026-12-09.md)
checks insertion of pure literals and the outside-type bound in the
actual trimmed slice. [Marked slice access](checkpoints/marked-slice-access-2026-12-10.md)
now transports that bound to genuine raw occurrences, uniformly in
the literal fringes. [The minimum-ideal reduction](checkpoints/minimum-anchors-2026-12-10.md)
then gives representatives of all realized types. Still open: forest
existence, nullable-input normalization, and the end-to-end evidence bound.
