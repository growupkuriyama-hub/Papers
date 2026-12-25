# Paper 13: 25 December verification crosswalk

Source edition, English and Japanese: **`daa17a4627287bc138edc220b5e01bc7421cf904`**.
The Lean run used the edition `e860439`, which had 43 numbered entries.
Two of them, Corollary 5.5 (Boolean tests) and the lemma on non-adjacency,
were then removed from the manuscript, and Section 2 was reordered. In the 41
remaining entries only symbols were renamed
([list](../research/notation-2026-12-25.ja.md)), except that Corollaries 7.5
and 7.6 now state less and that Definition 2.2 and the note in Lemma 2.9(b)
are worded differently, with the same class of good trim grammars. The Lean files keep the older names.
Inventory: 41 numbered entries, namely 32 mathematical statements,
seven definitions and two examples. This is an edition pin, not a
statement about later changes. The [24 December crosswalk](COVERAGE_DEC24.md)
is kept for the previous edition, which had a longer Section 6. Build and
audit results are in [checkpoint 322](checkpoints/322-dec25-section6-verification.md).

Entries marked **new** were proved for the editions of 24 and 25 December.
The others were proved earlier, and their statements were compared with
the text of 24 December. Only Lemmas 6.6 to 6.9 changed since then.

Later on 25 December the printed proofs of Lemmas 2.9, 5.4, 6.7 and 6.8 were
shortened. Their statements are the same, and so is that of Lemma 6.5, now
worded without a display. Lean was not run again: the Lean proofs of
Lemmas 6.7 and 6.8 follow the steps printed in the edition `1cfdfae`.

| No. | Entry | Lean witness and scope |
| --- | --- | --- |
| 2.1 | `def:sub` | `SubAt`, `SubUpTo`, `typedEquiv`, `TupleContext`: positive components, separated holes, possibly empty outer pieces. |
| 2.2 | `def:mcfg` | `Rule`, `Ordered`, `NonAdjacent`, `CountedMCFG`, `Admitted`: ordered, non-adjacent, linear and nondeleting templates with nonempty components, and trim presentations. |
| 2.3 | `def:measures` | `CountedMCFG` (its `g`), `ShortPlan`, `ruleWeight`, `ThicknessLE`: size, least yields, least length at a rule, rule thickness. |
| 2.4 | `def:transient` | `MinimalIdeal`, `FibreCondition`; `all_tests_iff_paper11` identifies this condition with the one used in the older quantifier wrappers. |
| 2.5 | `def:evidence` | `Characteristic`, `IsText`, `TxtExOn`, `SemanticLock`, `cost`, `seqCost`, `ForceBound`. |
| 2.6 | `th:main` | `evidence_boundary` and the four wrappers in `Dec19EvidenceQuantifierSmoke.lean`. The condition appears there as `RestrictedFibreCondition Set.univ s`, equivalent to the printed one by `all_tests_iff_paper11`. |
| 2.7 | `def:patterns` | `Atom`, `Realizes`, `singleTypes`. |
| 2.8 | `th:completion` | **new** `short_completions`: the count in (ii) runs over all words of transient type, slots carry single types, the pattern bound has no rank cap and (iv) is restricted to rank two. |
| 2.9 | `lem:geometry` | `addressed_node_intervals`, `corrected_geometry_short_witnesses`; **new** `rule_least_length` for the excess and for the least length at a rule. |
| 3.1 | `def:operator` | `PrintedDerives`, `PrintedPositive`, `ordinary_printed_accepts_iff`, `ordinary_printed_uncapped_iff`; **new** `Derives`, `Generates` for the word operator, and `word_iff_capped`, `word_iff_uncapped` for the language equality printed after the definition. |
| 3.2 | `lem:sound` | (a) `same_language_under_used_names`; (b) `ordinaryCode_valid`, and **new** `word_operator_sound`. |
| 3.3 | `prop:time` | `ordinaryRun_correct`, `ordinaryRun_steps`; **new** `membership_polynomial` bounds the step count by c(D+n+1)^d for fixed fan-out and cap, and `word_operator_membership` specializes it to the word operator. Steps are list operations of the checked program, which builds the grammar as part of the query. |
| 3.4 | `prop:witness` | `ordinary_characteristic`, `witnessSet_cost`; **new** `uncapped_characteristic`. For the word operator use `word_iff_native`. |
| 3.5 | `cor:internal` | `short_internal_classes`, `dec19_representative_quantifiers`. |
| 3.6 | `prop:ordinary` | `ordinary_linear_samples`, `quantitative_fixed_rank`. |
| 3.7 | `lem:binary` | `positive_binary_form`; **new** `binary_form`: one start symbol, total size at most 152 times the source size, short yields. |
| 3.8 | `prop:binary` | **new** `one_word_operator`: the operator is fixed before the hole bound, the target and the grammar; linear number of words and polynomial cost at every rank. |
| 3.9 | `prop:reduced` | `data_exact`, `uncapped_language_printed`, `printed_enlarged_valid`, `printed_uncapped_samples`. |
| 3.10 | `lem:texts` | `forces_inclusion`, `identifies`, `cheapest_repeat`. |
| 4.1 | `lem:weight` | `context_determines_weight`. |
| 4.2 | `lem:height` | `exists_annotated_height_bound`, `shortest_parse_height`. |
| 5.1 | `th:test` | `uniform_reduction_metered`, with its quadratic step count. |
| 5.2 | `completion:example:1` | `literal_transfer`. |
| 5.3 | `lem:savings` | `actual_postorder`, `postorder_savings`. |
| 5.4 | `lem:equal` | `records_for_unmarked_subtree`, `records_and_covers`, `unmarked_subtree_bound`. |
| 5.5 | `ex:cross` | `crossing_substitution`, `crossing_bad_fibre`, `crossing_not_generated_by_cfg`. |
| 6.1 | `lem:minimal` | **new** `minimal_cancellation`. |
| 6.2 | `lem:idem` | `idempotents_all`. |
| 6.3 | `lem:transientwords` | (a) **new** `transient_words_bounded`; (b) **new** `transient_classes_one_exp`, through `restricted_classes_one_exp`. |
| 6.4 | `cor:letters` | **new** `all_letters_iff_local_group` for the one-hole condition; with `evidence_boundary` this gives the printed corollary. |
| 6.5 | `lem:crossing` | `crossing_bound`. |
| 6.6 | `lem:short` | **new** `short_change_minimal`, with the printed number of blocks. It is proved for a power inside any subtree, as Lemma 6.8 uses it. |
| 6.7 | `lem:fewsites` | **new** `few_places`, by the steps printed before the proof was shortened (see above): `two_passes` for the endpoints and `short_exterior` for the exterior. Display (7) is `Tight.distinct`, and `SlotMinimum.tight` derives it from the minimality of a slot. |
| 6.8 | `lem:powerbound` | **new** `window_site` and `short_power_bound`, with an explicit constant depending on the size of the semigroup and on the length of w. |
| 6.9 | `lem:decomp` | **new** `shortest_slot_decomposition`, from the earlier `one_decomposition_shortest_only`; `slot_length_bound` adds the length of one slot. |
| 7.1 | `lem:source` | `source_substitution`. |
| 7.2 | `lem:boundary` | `boundary_word`. |
| 7.3 | `lem:encoded` | `padded_substitutable`, `padded_literal_replacement` (take empty pads). |
| 7.4 | `lem:delete` | `positiveSubst`, `finite_state_intersection`, `characteristic_forced`, `lock_forced`. |
| 7.5 | `cor:quant-completion` | **new** `reduction_two_holes`, `reduction_one_hole`; growth in `transient_classes_one_exp`. |
| 7.6 | `cor:quant-main` | **new** `one_word_learner`, `word_learner_update`, `update_polynomial`, `unavoidable_word`; for MCFGs `ordinary_linear_samples`, `ordinary_locks_and_learns`, `ordinary_prefix_bound`. |

## Scope

- The table matches statements. A Lean proof can follow another route
  than the printed one. For Lemmas 6.1, 6.3 and 6.6 it follows the
  printed route, and for Lemmas 6.7 and 6.8 the route printed in the
  edition `1cfdfae`. Lemma 6.9 uses an earlier proof with the same records.
- The sum over the slots at the end of Section 6 is not a separate
  theorem with the printed bound. Theorem 2.8 itself is proved in
  `short_completions`, with a polynomial obtained by the earlier route.
- The comparison of the Lean statements with the printed ones was made
  by an AI (Claude). It has not been reviewed independently.
- Constants in Lean are explicit and sometimes larger than those in the
  text, for instance 152 in Lemma 3.7. The orders are the printed ones.
- Time means steps of the checked programs on lists, not running time
  on a machine. Computability of the operators is that of the Lean
  definitions and is not stated as a separate theorem.

## Not covered

- Remarks and examples in running prose, in particular the comparison
  of the languages W_n with their short samples in the introduction.
- The comparison section, citations, and claims about other papers.
- The figures, the finite checks in `checks/`, and the bibliography.
- The two entries removed on 25 December. Their Lean proofs remain:
  `nonadjacency_normal_form` for the lemma on non-adjacency, and
  `boolean_empty_exact`, `inclusion_decision`, `equivalence_decision` for
  the Boolean tests. See the [record](../research/tightening-2026-12-25.ja.md).
- The regular tests removed on 24 December, and the local period of
  arbitrary successful trees, removed on 25 December. Their Lean proofs remain.
  See the [archived text](../research/regular-tests-2026-12-24/README.ja.md)
  and the [record](../research/section6-lightening-adoption-2026-12-25.ja.md).
