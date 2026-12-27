# Paper 13: 28 December verification crosswalk

Source edition, English and Japanese: **`8a01a4f44f32898b1832699e93f71e8f1eb79a73`**.
Inventory: 41 numbered entries.

**The verification of this edition is not complete.** Since 27 December the
upper bounds are stated for arbitrary trim MCFGs, whose components may be empty.
The column Scope says what the Lean witness covers.

- **all**: the printed scope.
- **good**: only presentations with good rules and nonempty components.

Entries marked good need new proofs for empty components. For CFGs, that is at
fan-out one, empty right-hand sides are covered (3.8 and 3.9). The gap is
at fan-out two or more.

| No. | Entry | Scope | Lean witness |
| --- | --- | --- | --- |
| 2.1 | `def:sub` | all | `SubAt`, `SubUpTo`, `typedEquiv`, `TupleContext`: positive components, separated holes, possibly empty outer pieces. |
| 2.2 | `def:mcfg` | all | `General.Rule`, `General.Grammar`, `General.Der`, `General.Ctx`, `General.Trim`: arbitrary templates, empty components allowed. The older `CountedMCFG` is the good case. |
| 2.3 | `def:measures` | all | `General.mu`, `General.ruleMu`, `General.ThickLE`; `empty_word_measures` for the language of the empty word. `General.size` for |G|. |
| 2.4 | `lem:geometry` | all | (a) `General.Ctx.accepts`, `fill_down`; the claim on good rules is `addressed_node_intervals`. (b) `mu_le_ruleMu`, `ruleMu_le`, `mu_le_thick`; `thick_le_size` for the last inequality, with `General.size`. (c) `General.short_surrounding`, with the bound M(τ+(f+1)Mτ), M = |V|·2^(f+1). This is quadratic in |V|. The printed bound is linear. |
| 2.5 | `def:transient` | all | `MinimalIdeal`, `FibreCondition`. **new** `tc_iff_primitive` for the reformulation by one primitive word that follows the definition, with a shortest word of length at most the size of the semigroup; `tc_table_test` for a polynomial number of steps from the table and the letter images. The checked test uses products in the table. It does not certify each step of the printed minimal-ideal computation and product-automaton construction. |
| 2.6 | `def:evidence` | all | `Characteristic`, `IsText`, `TxtExOn`, `SemanticLock`, `cost`, `seqCost`. |
| 2.7 | `th:main` | good | `EditionDec28.evidence_upper` for (a), with one executable operator fixed before the target, and `EditionDec28.evidence_lower` for (b). The target {λ} is included (`one_characteristic`). Part (b) is complete, since its presentations are good. Part (a) is checked for good presentations only. |
| 2.8 | `def:patterns` | all | `Atom`, `Realizes`, `singleTypes`. |
| 2.9 | `th:completion` | good | `EditionDec28.completion_upper`. The remark that w_n is the only completion is part of `evidence_lower`. |
| 3.1 | `def:operator` | all | `PrintedDerives`, `PrintedPositive`, `ordinary_printed_accepts_iff`, `ordinary_printed_uncapped_iff`; `Derives`, `Generates` for the word operator. The rule Ŝ → λ is the Boolean component of `codeLanguage`. |
| 3.2 | `lem:splits` | all | **new** `lemma_3_2`, both equalities, from `word_iff_native` and `word_iff_uncapped`. The uncapped grammar is represented with the length of the longest datum as cap. |
| 3.3 | `lem:sound` | all | (a) `same_language_under_used_names`; (b) `ordinaryCode_valid`, and `word_operator_sound`. |
| 3.4 | `prop:time` | all | `ordinaryRun_correct`, `ordinaryRun_steps`; `membership_polynomial` bounds the step count by c(D+n+1)^d for fixed fan-out and cap, and `word_operator_membership` specializes it to the word operator. Steps are list operations of the checked program, which builds the grammar as part of the query. |
| 3.5 | `prop:witness` | good | `ordinary_characteristic`, `witnessSet_cost`; `uncapped_characteristic`. For the word operator use `word_iff_native`. |
| 3.6 | `cor:internal` | good | `short_internal_classes`, `dec19_representative_quantifiers`. The new step for presentations with empty components uses Lemma 2.4(c), which is checked. |
| 3.7 | `prop:ordinary` | good | `ordinary_linear_samples`, `quantitative_fixed_rank`. |
| 3.8 | `lem:binary` | all | `positive_binary_form`; `binary_form`: one start symbol, total size at most 152 times the source size, short yields. |
| 3.9 | `prop:binary` | all | `one_word_operator`: the operator is fixed before the hole bound, the target and the grammar; linear number of words and polynomial cost at every rank. |
| 3.10 | `prop:reduced` | good | `data_exact`, `uncapped_language_printed`, `printed_enlarged_valid`, `printed_uncapped_samples`. |
| 3.11 | `lem:texts` | all | `Conservative.identifies` and `Conservative.at_most_one_change`; `EditionDec28.conservative_identifies` for the actual operators. |
| 3.12 | `cor:quant-main` | good | `one_word_learner`, `word_learner_update`, `update_polynomial`; **new** `word_update_polynomial` and `tuple_update_polynomial` in the printed form; for MCFGs `ordinary_linear_samples`, `ordinary_locks_and_learns`, `ordinary_prefix_bound`. The lower bound of the former Corollary 7.6 is `unavoidable_word`. The checked update times are for the learner with an update at the first repetition. A step of the conservative learner does the same membership test and at most the same recomputation, but its step count has no separate theorem. |
| 4.1 | `lem:weight` | all | `context_determines_weight`. |
| 4.2 | `lem:height` | good | `exists_annotated_height_bound`, `shortest_parse_height`. |
| 5.1 | `th:test` | all | `uniform_reduction_metered`, with its quadratic step count. |
| 5.2 | `completion:example:1` | all | `literal_transfer`. |
| 5.3 | `lem:savings` | good | `actual_postorder`, `postorder_savings`. |
| 5.4 | `lem:equal` | good | `records_for_unmarked_subtree`, `records_and_covers`, `unmarked_subtree_bound`. |
| 6.1 | `lem:minimal` | all | `minimal_cancellation`. |
| 6.2 | `lem:idem` | all | `idempotents_all`. |
| 6.3 | `lem:transientwords` | all | (a) `transient_words_bounded`; (b) `transient_classes_one_exp`, through `restricted_classes_one_exp`. |
| 6.4 | `lem:short` | all | `repeated_cut_records` for the powers of primitive words and `interval_change` for the short change, with the printed number of records `recordCount`, by the printed steps: `prefix_not_shortened`, `records_repeat`, `repeated_record`. |
| 6.5 | `lem:fewsites` | all | `four_edge_paths`, by the printed steps: `edge_exists`, `many_paths`, `lowest_label`, `path_exchange`, `exchange_exponent`. Display (5) is `Tight.distinct`. |
| 6.6 | `lem:powerbound` | all | `path_window` and `path_power_bound`, with an explicit constant depending on the size of the semigroup and on the length of w. |
| 6.7 | `lem:decomp` | all | `shortest_slot_decomposition`, from the earlier `one_decomposition_shortest_only`; `path_slot_length` adds the length of one slot, using Lemma 6.7. |
| 7.1 | `lem:source` | all | `source_substitution`. |
| 7.2 | `lem:boundary` | all | `boundary_word`. |
| 7.3 | `lem:encoded` | all | `padded_substitutable`, `padded_literal_replacement` (take empty pads). |
| 7.4 | `lem:delete` | all | `positiveSubst`, `finite_state_intersection`, `characteristic_forced`, `lock_forced`. |
| 7.5 | `cor:letters` | all | `all_letters_iff_local_group` for the one-hole condition; with `evidence_boundary` this gives the printed corollary. |
| 8.1 | `ex:cross` | all | `crossing_substitution`, `crossing_bad_fibre`, `crossing_not_generated_by_cfg`; **new**, for the nested language, `nested_substitution` for every number of holes, `nested_grammar_exact`, `nested_not_regular`, `nested_untyped_failure`. |
| 8.2 | `prop:secondhole` | all | (a) `SecondHole.no_typing`, (b) `SecondHole.twin_one_hole` with `twin_no_typing`, (c) `SecondHole.mix_every_typing` for every number of holes. |

## What is missing

1. Lemma 4.2 with a mark for empty components.
2. Section 5.2 (Lemmas 5.3 and 5.4 and the proof of Theorem 2.9 for two or more
   holes) when components of a subtree may be empty.
3. Section 3.2: sorts, traces, and Proposition 3.5 and Corollary 3.6 with a
   context for each sort. The first ingredient of Corollary 3.6, the short
   surrounding of Lemma 2.4(c), is checked. The step that moves one letter is not.
4. Propositions 3.7 and 3.10 and Theorem 2.7(a) for these presentations.

## New files

- `P13/GeneralGrammar.lean`, `P13/GeneralThickness.lean`, `P13/GeneralSurround.lean`: arbitrary MCFGs and Lemma 2.4.
- `P13/ConservativeLearner.lean`: Lemma 3.11.
- `P13/SecondHolePrice.lean`: Proposition 8.2.
- `P13/EditionDec28.lean`: the printed forms of Theorems 2.7 and 2.9 for good presentations.
- `Dec28EditionSmoke.lean`, `Dec28GeneralSmoke.lean`: tests and axioms.

The match between Lean and printed statements was made by an AI and has not been
reviewed independently. For the entries that did not change, see the scope notes
in [COVERAGE_DEC26.md](COVERAGE_DEC26.md).
