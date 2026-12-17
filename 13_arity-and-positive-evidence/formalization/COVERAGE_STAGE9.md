# Paper 13: Stage 9 bilingual Lean crosswalk

Manuscript source: **88ce714**, English `main.tex` and Japanese
`japanese/main_JP.tex` with their respective include trees. PDFs:
**75ac695**. These identifiers are manuscript versions, not the commit
containing the verification. [Stage 5 coverage](COVERAGE.md) is historical:
its numbering, old fixed-rank cap, Appendix A–C, and Section 9 are not the
current paper. The archived proofs are not counted here.

**Renumbering of 17 December 2026.** The revision plan of that date
(items 1–9; see [research/SCOPE-TRIM-2026-12-17.ja.md](../research/SCOPE-TRIM-2026-12-17.ja.md))
restated Theorem 2.6 with explicit quantifiers, added unnumbered
definitions (Evidence; the tuple operator) and removed Lemma 4.3,
Example 7.5 and Corollaries 7.9 and 7.11 from the manuscript. The
numbers below follow the manuscript after that revision. Rows marked
*removed* keep their Lean witnesses as formalization assets but are no
longer printed. The Lean development was not re-run for this
revision, and the match of the restated Theorem 2.6 and of the explicit
tuple operator with the existing witnesses has not been rechecked.

Before the renumbering, the 44 numbered entries were 37 mathematical statements (24 lemmas,
4 theorems, 4 propositions, 5 corollaries), 3 definitions, and 4 examples.
After it, 40 remain: 34 statements (23 lemmas, 4 theorems, 4 propositions,
3 corollaries), 3 definitions and 3 examples.
The table lists their Lean witnesses. A mapped proof may use an
equivalent constructively checked route rather than formalizing a cited
general-purpose external theorem. Positive grammar presentations and the
separate nullable bit encode the paper's epsilon convention. Runtime
bounds are at their declared fixed-typing list-cell or indexed table
operation model, not timing measurements or binary work-tape bounds.

| No. | Current label / entry | Lean witness and scope |
| --- | --- | --- |
| 2.1 | `lem:onecontext` | `one_context_one_class`, `context_determines_length`, `rectangle`: actual tuple contexts at the stated arity. |
| 2.2 | `def:mcfg` (definition) | Native `MCFG.Rule`, ordered and non-adjacent linear nondeleting templates, materialized counted productions and successful-use trim; syntactic and derived conditions are separated in the native presentations. |
| 2.3 | `def:measures` (definition) | Counted production count plus RHS debit, shortest positive nonterminal yields and shortest successful sentence using each rule; `exact_geometry_thickness` links the two numerical measures rather than identifying them. |
| 2.4 | `lem:geometry` | `addressed_node_intervals`, `corrected_geometry_short_witnesses`, `prune_only_unused`: actual positions, both thickness inequalities and a reaching context; successful use of every declared label. |
| 2.5 | `lem:nonadjacent` | `nonadjacency_normal_form`: both derivation directions, rank/fan-out, size and thickness for the same materialized grammar. |
| 2.6 | `th:main` | `MainEvidence.evidence_boundary`: four separate uniform equivalences; on failure `negative_all` uses the same rank-two hard family. |
| 2.7 | `th:completion` | `independent_observation_classification`, `independent_observation_failure`: one-hole and multi-hole routes, positive test completions uniform without a rank cap. |
| 2.8 | `prop:sharper` | `quantitative_fixed_rank`, `quantitative_representatives`, `diagonal_required_word`, `independent_observation_failure`; revised capped operator in `fixed_cap_exact`. Cardinality, total cost and computation are separate. |
| 2.9 | `th:pair` | `test_fibre_failure_iff_blockWitness`, `dfa_to_three_blocks`, `three_blocks_to_dfa`, `test_fibre_independent_of_morphism`; distinct equal-length positive blocks, correct directed separation and reset, any recognizing complete DFA. |
| 2.10 | `cor:intrinsic` | `test_fibre_independent_of_morphism`, `separate_tests`, `regular_test_fibre_quadratic`; per complete DFA `O(Σ-size × n²)` indexed graph pipeline, including both SCC computations and all markings. Empty alphabet is vacuous. |
| 3.1 | `lem:minimal` | `minimal_ideal_iff_minimum_image`: a faithful finite action; minimum image by ideal membership, and converse. |
| 3.2 | `lem:idem` | `idempotents_all`: an idempotent below every idempotent in the minimal ideal, and the converse and forward characterization of minimal idempotents. |
| 3.3 | `lem:restricted` | `minimal_subset_safe`, `all_tests_iff_paper11`, `restricted_bounded_cover`, `exponential_outside_safe`: all four clauses. |
| 3.4 | `ex:direction` (example) | `requiring_exposes_none`, `forbidding_exposes_identity`, `direction_changes_one_hole_growth`. |
| 3.5 | `th:test` | `Collect.uniform_reduction_metered`: length/type/count and distribution preservation, fixed bounded regular cover, degree and quadratic debit. |
| 3.6 | Two occurrences (example) | `Examples.TwoOccurrences.literal_transfer`: exact words and both choices of middle. |
| 3.7 | `th:boolean` | `boolean_empty_exact`, `inclusion_decision`, `equivalence_decision` (CP277): effective cover, joint exponents and Boolean existence, with a separate epsilon bit. No blanket Presburger library claim. |
| 3.8 | `ex:cross` (example) | Crossing grammar and pumping modules; `crossing_not_generated_by_cfg`, `CrossingExample`: native grammar and type test, preservation of the matching counts for arbitrary arity, and independent CFG pumping proof. |
| 4.1 | `lem:weight` | `context_determines_weight`: even when the two displayed segmentations differ. |
| 4.2 | `lem:height` | `exists_annotated_height_bound` and `shortest_parse_height`: literal annotation of a shortest completion, `N*q^(2f)` path bound with min-node tie-break. |
| removed (now display (M_A), `eq:movepow`) | `lem:move` | `move_idempotent_powers`: four-copy premise and every positive gap/exterior. |
| 4.3 | `lem:savings` | `postorder_savings`: ordered actual changes, distinct savings, and accumulated inserted cost. |
| 4.4 | `lem:equal` | `records_and_covers` and aligned reset machinery: actual original-position sets, equal savings and the bound off the marked paths. |
| 5.1 | `lem:crossing` | `crossing_bound`: three cases on actual parse cuts and the bound from the common records. |
| 5.2 | `lem:powers` | `distinct_powers_of_le_period`: up to the least positive return, including infinite period. |
| 5.3 | `lem:sites` | `sites_with_literal_replay`, `select_guarded_frames`: disjoint aligned padded positions, literal replay with common label and word, explicit selection count. |
| 5.4 | `lem:fewsites` | `few_sites_pair_floor` (CP305): only the printed short `2F+H₀` floor. Equal pair images propagate along actual selected bridges; the display budget is only for the crossing bound. |
| 5.5 | `lem:period` | `short_pair_local_period_cutoff` (CP306): exact `shortGamma` recurrence and number of image-size levels; actual nested aligned changes. |
| 5.6 | `lem:decomp` | `one_decomposition_shortest_only` and `replace_slot_power` (CP307–309): ordinary shortest-only premise, actual edits, greedy cut partition, bounded jointly idempotent bases and positive residues. Current shortest-slot estimate consumes both 5.5 and 5.6. |
| 6.1 | `lem:source` | `SourceParser.source_substitution`: genuine source factors with the length-three bound even at empty cuts. |
| 6.2 | `lem:boundary` | `Lower.boundary_word`: literal occurrence and boundary synchronization. |
| 6.3 | `lem:encoded` | `Lower.padded_substitutable`, `padded_literal_replacement`: arbitrary physical cuts and genuine recovering splice. |
| 6.4 | `lem:delete` | `DeleteOutputType`: regular deletion, promise, sample exclusion, and semantic-lock exclusion when deletion has a text. |
| 7.1 | `def:ruletest` (definition) | `SortedLearning.Signature.Test`, `FromTests`, `Selected` with identity observation on already expanded data. |
| 7.2 | `prop:sorted` | `selected_characteristic`, `witness_length_cost`, `witness_count` specialize to the identity observation as printed. |
| 7.3 | `cor:internal` | `short_internal_classes`, `short_root_types`: use a shared short context without claiming the representative must be an original yield. |
| 7.4 | `prop:ordinary` | `ordinaryRun_correct`, `ordinaryRun_steps` and characteristic witness theorem for the same native test operator and fixed-rank measurement. |
| removed (was 7.5) | Short representative (example) | `shortest_unmarked_yield_and_rep`, `every_rule_short_witness`, `positive_target_all_rectangles`. |
| 7.5 | `lem:binary` | `positive_binary_form`: positive language, actual productive reachable labels, size and shortest-yield bound. |
| 7.6 | `lem:enlarge` | `EnlargedData.enlarged_data`, `NativeEnlargedOperator.valid`, `characteristic`, `image_bounds`; finite length level sets, no idempotence hypothesis. |
| 7.7 | `prop:reduced` | `uncapped_reduced_samples`, `uncappedCode_valid`: the unrestricted preimage on general input, one fixed bounded regular domain, uncapped finite effective reconstruction, no uncapped polynomial runtime asserted. |
| removed (was 7.9) | `cor:cap` | `FixedCapRevised.fixed_cap_exact` (CP298–304), same cap as target (including cap 1), size and marked thickness, exact domain `2fc+2f+1`, normal-range sample, actual metered learner. |
| 7.8 | `lem:texts` | `forces_inclusion`, `identifies`, `cheapest_repeat`, `empty_target_zero_evidence`: literal convergence after one restart, correct cost and nonempty-text condition. |
| removed (was 7.11) | `cor:labels` | `regular_cell_operator`, `dfa_label_representative`: computed finite joint action and transferred promise. |

Rechecked the current structurally changed English/Japanese statements:
both use the three-block witness with positive equal-length blocks;
the DFA input is a complete per-test DFA; the short-pair floor contains
both aligned cuts and the initial `A^(u_i)`; the local period is cut
off at `min(ν,ρ_L(A))`; the decomposition assumes only shortest
ordinary replacements; the no-cap and fixed-cap conclusions distinguish
their resource claims and domains. Renamed variables do not change
the parameters of the reused formalizations.
