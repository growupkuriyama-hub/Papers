# Paper 13: 28 December verification crosswalk

Source edition, English and Japanese: **`8a01a4f44f32898b1832699e93f71e8f1eb79a73`**.
Inventory: 41 numbered entries. Later on 28 December Lemma 2.4(c), the proof of
Corollary 3.6 and the collection of copies in Section 5.2 were revised (`6478503d`). The table
refers to the revised text. The numbers did not change.

**Every numbered entry has a Lean witness in the printed scope**: arbitrary trim MCFGs,
whose components may be empty, of any rank. In the column Scope, **all** means the
printed scope.

The new modules use lists of words. `General.Presents s f h G P t` collects the
hypotheses on a presentation, `General.size` is |G|, and `General.ThickLE G t`
says that the rule thickness is at most t. As in earlier editions the main
statements assume that the typing is onto.

| No. | Entry | Scope | Lean witness |
| --- | --- | --- | --- |
| 2.1 | `def:sub` | all | `SubAt`, `SubUpTo`, `typedEquiv`, `TupleContext`: positive components, separated holes, possibly empty outer pieces. |
| 2.2 | `def:mcfg` | all | `General.Rule`, `General.Grammar`, `General.Der`, `General.Ctx`, `General.Trim`: arbitrary templates, empty components allowed. The older `CountedMCFG` is the good case. |
| 2.3 | `def:measures` | all | `General.mu`, `General.ruleMu`, `General.ThickLE`; `empty_word_measures` for the language of the empty word. `General.size` for |G|. |
| 2.4 | `lem:geometry` | all | (a) `General.Ctx.accepts`, `fill_down`; the claim on good rules (`good_context`, `goodPart`) was printed until 28 December and has been removed from the lemma. (b) `mu_le_ruleMu`, `ruleMu_le`, `mu_le_thick`; `thick_le_size` for the last inequality, with `General.size`. (c) `General.short_around`, with the printed bound |V|τ, for the statement printed since the revision of 28 December. The statement at `8a01a4f4` also keeps gaps nonempty; it is `General.short_surrounding`, with a bound quadratic in |V|. |
| 2.5 | `def:transient` | all | `MinimalIdeal`, `FibreCondition`. **new** `tc_iff_primitive` for the reformulation by one primitive word that follows the definition, with a shortest word of length at most the size of the semigroup; `tc_table_test` for a polynomial number of steps from the table and the letter images. The checked test uses products in the table. It does not certify each step of the printed minimal-ideal computation and product-automaton construction. |
| 2.6 | `def:evidence` | all | `Characteristic`, `IsText`, `TxtExOn`, `SemanticLock`, `cost`, `seqCost`. |
| 2.7 | `th:main` | all | `General.evidence_upper` for (a), with the computable operator `mainOperator` fixed before the target: Rec_s at fan-out one, MRec on enlarged data otherwise. `General.evidence_lower` for (b): success is required for all targets, the hard targets are given by good presentations of rank two and linear size and thickness. The target {λ} is included. |
| 2.8 | `def:patterns` | all | `Atom`, `Realizes`, `singleTypes`. |
| 2.9 | `th:completion` | all | `General.completion_upper`. For two or more holes `General.short_completions`, for one hole through the binary form. The remark that w_n is the only completion is part of `General.evidence_lower`. |
| 3.1 | `def:operator` | all | `PrintedDerives`, `PrintedPositive`, `ordinary_printed_accepts_iff`, `ordinary_printed_uncapped_iff`; `Derives`, `Generates` for the word operator. The rule Ŝ → λ is the Boolean component of `codeLanguage`. |
| 3.2 | `lem:splits` | all | **new** `lemma_3_2`, both equalities, from `word_iff_native` and `word_iff_uncapped`. The uncapped grammar is represented with the length of the longest datum as cap. |
| 3.3 | `lem:sound` | all | (a) `same_language_under_used_names`; (b) `ordinaryCode_valid`, and `word_operator_sound`. |
| 3.4 | `prop:time` | all | `ordinaryRun_correct`, `ordinaryRun_steps`; `membership_polynomial` bounds the step count by c(D+n+1)^d for fixed fan-out and cap, and `word_operator_membership` specializes it to the word operator. Steps are list operations of the checked program, which builds the grammar as part of the query. |
| 3.5 | `prop:witness` | all | `General.sample`, `sample_spec`, `names_derive`, `names_generate` and `printed_of_names`; `ruleWord_length` gives the printed length bound. `Sort'` and `sortOf` are the printed sorts: the nonterminal, the empty components, the joined places and the type of the trace, with at most 4^f(|S|+1)^f for each nonterminal (`code_card`, `sortFrom_surj`). `Key` is an annotated rule, and `tpl_annot` gives one good template for all its nodes. `sort_class`: all traces of a sort lie in one class. `MD.printed` connects the derivations to the tuple operator of 3.1. For the word operator use `word_iff_native`. |
| 3.6 | `cor:internal` | all | `General.short_representatives`, from `exists_name`, by the printed proof. |
| 3.7 | `prop:ordinary` | all | `General.fixed_rank_upper`: O(|G|) words, polynomial cost, any cap c ≥ 1, one or more holes. |
| 3.8 | `lem:binary` | all | `positive_binary_form`; `binary_form`: one start symbol, total size at most 152 times the source size, short yields. |
| 3.9 | `prop:binary` | all | `General.word_samples` for MCFGs of fan-out one; `one_word_operator` for CFGs with an operator fixed before the hole bound. Linear number of words and polynomial cost at every rank. |
| 3.10 | `prop:reduced` | all | `General.reduced_samples`; the sample lies in the bounded language. `data_exact`, `uncapped_language_printed`, `printed_enlarged_valid` for the operator. |
| 3.11 | `lem:texts` | all | `Conservative.identifies` and `Conservative.at_most_one_change`; `General.conservative_learner` for the operators and targets of 2.7. |
| 3.12 | `cor:quant-main` | all | `General.word_samples` and `General.fixed_rank_upper` for the samples, `General.conservative_learner` for identification, `Conservative.update_time` for the update time of the conservative learner. `Conservative.mrun_learner` shows that the measured program computes that learner. A step is charged for the membership test, and on rejection also for the construction from the new data. |
| 4.1 | `lem:weight` | all | `context_determines_weight`. |
| 4.2 | `lem:height` | all | `General.fewest_nodes_height`: a parse with fewest nodes, any nondeterministic automaton without epsilon transitions with n states, and the bound |V|(n²+1)^f. `fits_iff_accepts` gives an automaton with (m+1)(|S|+1) states for a partial word of size m. |
| 5.1 | `th:test` | all | `uniform_reduction_metered`, with its quadratic step count. |
| 5.2 | `completion:example:1` | all | `literal_transfer`. |
| 5.3 | `lem:savings` | all | `General.visits` is the list of postorder visits and `visits_length` its length. (a) `Sel.der`, `visits_drop`; (b) `savings_count`; (c) `visits_inserted`, which also bounds the number of reset subtrees by r·H. |
| 5.4 | `lem:equal` | all | `General.residues_determine`, for any two selections (`Sel`) of disjoint subtrees with the same record. `collect` is the collection of the copies, `subtree_bound` the bound n ≤ τ·N_rec. |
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

## Notes

- The constants of Section 5.2 differ slightly. Lean bounds the number of blocks by
  m(b+1) and gives a one-letter block its own case.
- The test of TC(s) in the text after Definition 2.5 is checked with products in the
  table (`tc_table_test`). The printed computation with the minimal ideal and a product automaton is
  not certified step by step. This text has no number.
- Steps are list operations of the checked programs.
- Other remarks without a number are covered only if COVERAGE_DEC26.md lists them.

## Files for this edition

- `P13/GeneralGrammar.lean`, `GeneralThickness.lean`, `GeneralSurround.lean`: Section 2.
- `P13/GeneralGood.lean`: the claim on good rules in the earlier Lemma 2.4(a), no longer printed.
- `P13/GeneralHeight.lean`, `GeneralTree.lean`, `GeneralPattern.lean`: Section 4.
- `P13/GeneralExchange.lean`, `GeneralDense.lean`, `GeneralPostorder.lean`, `GeneralMarked.lean`,
  `GeneralCompletion.lean`, `GeneralTheorem29.lean`: Section 5.2 and Theorem 2.9.
- `P13/GeneralTrace.lean`, `GeneralTemplate.lean`, `GeneralJoins.lean`, `GeneralNames.lean`,
  `GeneralWitness.lean`, `GeneralOperator.lean`, `GeneralSamples.lean`: Section 3.
- `P13/GeneralFanOne.lean`, `GeneralEdition.lean`: one hole, good presentations as
  presentations, and the main statements.
- `P13/ConservativeLearner.lean`, `GeneralLearnerTime.lean`: Lemma 3.11 and the update time. `P13/SecondHolePrice.lean`: Proposition 8.2.
- `P13/EditionDec28.lean`: the same main statements for good presentations.
- `Dec28PrintedSmoke.lean`, `Dec28CompletionSmoke.lean`, `Dec28EditionSmoke.lean`,
  `Dec28GeneralSmoke.lean`: tests and axioms. The first shows that {λ} is a target
  through the rule S → λ.

The match between Lean and printed statements was made by an AI and has not been
reviewed independently. For the entries that did not change, see the scope notes
in [COVERAGE_DEC26.md](COVERAGE_DEC26.md).
