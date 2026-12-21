# Paper 13: 19 December bilingual verification crosswalk

Source edition (English and Japanese includes): **`c5db9b18098cc6caaa32599c1fb77406df989eb5`**
(#854). This is an edition pin, not a promise about subsequent changes
on main. [Stage 9](COVERAGE_STAGE9.md) retains the older audit and its
removed entries. Current inventory: 34 mathematical statements, three
numbered definitions, three numbered examples, two unnumbered
definitions. Build, regression and axiom-audit results are in
[the final checkpoint](checkpoints/320-dec19-final-verification.md).

**Notation of 21 December 2026.** The minimal ideal of the test semigroup, formerly \(K_t\), is now written \(J_{\mathsf T}\) through the macro `\minideal` (defined once in `main.tex` and `japanese/main_JP.tex`); a local image set in Section 5 formerly called \(J\) is now \(Q\). Only symbols changed; Lean names and statements are unaffected.

**Notation of 20 December 2026.** The manuscript now writes the rule thickness as \(\tau_{\mathrm{rule}}\) (formerly \(T\)) and the CFG variant as \(\tau_{\mathrm{rule},G}\) (formerly \(T_G\)); \(\tau\) is unchanged. Only the symbol changed; Lean names and statements are unaffected.

**Renumbering of 20 December 2026.** The formal-exposition revision
([research/FORMAL-EXPOSITION-2026-12-20.ja.md](../research/FORMAL-EXPOSITION-2026-12-20.ja.md))
renumbered Section 2 only: 2.1→2.2, 2.2→2.3, 2.3→2.4, 2.4→2.5, 2.5→2.6,
2.6→2.9, 2.7→2.12, 2.8→2.13, 2.9→2.14, 2.10→2.15, and the unnumbered
Evidence definition became Definition 2.8. New entries: Definitions 2.1,
2.7, 2.11 (existing prose definitions, now numbered) and Example 2.10.
The text of every numbered statement is unchanged; the numbers in the
table below are those before this revision. Lean was not re-run.

| No. | Current entry | Lean witness and scope |
| --- | --- | --- |
| 2.1 | `lem:onecontext` | `dec19_pair_at_type`, `one_context_one_class`, `dec19_length_at_type`, `dec19_rectangle_iff`; the length premise is restricted to the specified type. The relocated refinement step uses `subTwo_refine` / `subTwo_joint`. |
| 2.2 | `def:mcfg` (definition) | Native `MCFG.Rule`, ordered and non-adjacent linear nondeleting templates, materialized counted productions and successful-use trim; syntactic and derived conditions are separated in the native presentations. |
| 2.3 | `def:measures` (definition) | Counted production count plus RHS debit, shortest positive nonterminal yields and shortest successful sentence using each rule; `exact_geometry_thickness` links the two numerical measures rather than identifying them. |
| 2.4 | `lem:geometry` | `addressed_node_intervals`, `corrected_geometry_short_witnesses`, `prune_only_unused`: actual positions, both thickness inequalities and a reaching context; successful use of every declared label. |
| 2.5 | `lem:nonadjacent` | `nonadjacency_normal_form`: both derivation directions, rank/fan-out, size and thickness for the same materialized grammar. |
| 2.6 | `th:main` | `MainEvidence.evidence_boundary` and the four current quantifier wrappers in `Dec19EvidenceQuantifierSmoke.lean`; the same learner handles empty targets in `dec19_locking_all_quantifiers`. Negative directions use the rank-two language and deletion. |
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
| 4.3 | `lem:savings` | `actual_postorder` and `postorder_savings`: real trees, a distinct-level count, strict greatest-level gap, and currently installed frontier mass (CP314). |
| 4.4 | `lem:equal` | `records_for_unmarked_subtree`, `records_and_covers`, `AlignedReset.same_weight`, `unmarked_subtree_bound` (CP315): equal total saving, not componentwise saving. |
| 5.1 | `lem:crossing` | `crossing_bound`: three cases on actual parse cuts and the bound from the common records. |
| 5.2 | `lem:powers` | `distinct_powers_of_le_period`: up to the least positive return, including infinite period. |
| 5.3 | `lem:sites` | `sites_with_literal_replay` and `select_guarded_frames`: grouped by label and rounding, disjoint kept frames, literal replay for a common replacement. The revised proof spells out the same grouping, incomparability and selection. |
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
| 7.4 | `prop:ordinary` | `ordinaryRun_correct`, `ordinaryRun_steps`, native characteristic witnesses, and `ordinary_printed_accepts_iff` for the explicit fixed-cap operator (CP317). The time statement is an implementation bound, not a wall-clock measurement. |
| 7.5 | `lem:binary` | `positive_binary_form`: positive language, actual productive reachable labels, size and shortest-yield bound. |
| 7.6 | `lem:enlarge` | `EnlargedData.enlarged_data`, `NativeEnlargedOperator.valid`, `characteristic`, `image_bounds`; finite length level sets, no idempotence hypothesis. |
| 7.7 | `prop:reduced` | `data_exact`, `uncapped_language_printed`, `printed_enlarged_valid`, `printed_uncapped_samples` (CP318), actual unrestricted preimage and grammar. No unrestricted polynomial-time enumeration is asserted. |
| 7.8 | `lem:texts` | `forces_inclusion`, `identifies`, `cheapest_repeat` and the fresh `dec19_empty_initial_lock`: one restart, syntactic stabilization, semantic lock and the empty-input case. |

## New unnumbered definitions and retained mathematical dependencies

- **Evidence:** `OperatorTexts.Characteristic`, `P11.IsText`,
  `P11.TxtExOn`, `P11.SemanticLock`, `MainEvidence.cost`,
  `MainEvidence.seqCost`, `ForceBound`, and the current four quantified
  wrappers. Characteristic samples quantify over every admissible
  intermediate finite data set. Locking is semantic, identification
  is eventual constancy of the grammar, and set and list costs differ
  when there are repetitions. The one learner in the all-target
  wrapper also has an actual empty lock.
- **Tuple operator:** `PrintedDerives`, `PrintedPositive`,
  `ordinary_printed_accepts_iff`, `ordinary_printed_uncapped_iff`, and
  `uncapped_language_printed`. Exact strict links and explicit
  decompositions agree with the native hypothesis after the start
  and nullable conventions are included.
- Display (M_A) is still used: `move_idempotent_powers` preserves all
  tested distributions across the positive gap. The former numbered
  short-name example survives in prose and continues to have the
  separate `shortest_unmarked_yield_and_rep` witness. Removed capped
  and regular-cell corollaries are not counted in this edition.

## Correspondence notes

The #852 pairwise formulation and the #854 move to §3 are checked
explicitly. The crossing-components example proves the same
non-context-freeness by a checked pumping route, rather than requiring
the textbook citation used in the current prose to be postulated in
Lean. The witness annotation proposition uses the successful derivations
already encoded in the prior checked presentation. Named cut positions
and local variables have changed spellings; the exact short-change
floor, least-period cutoff and shortest-only replacement requirement
are retained. The current period proof gives a polynomial bound and
no longer advertises the removed explicit image-size exponent.
