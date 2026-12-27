# Paper 13: 26 December verification crosswalk

Source edition, English and Japanese: **`074a65a20be39792331b0e48a62ecedca1c60852`**.
Inventory: 40 numbered entries, namely 31 mathematical statements, seven
definitions and two examples. See [checkpoint 325](checkpoints/325-semantic-lock.md)
for the proof commit and the checks on this edition.

## Numbering in the edition of 27 December

The table below keeps the numbers of `074a65a2`, the edition that was
checked. Sections 2 and 6 were reordered on 27 December, so these numbers differ
in the current manuscript. The LaTeX labels are unchanged.

| Label | Number in this file | Current number |
| --- | --- | --- |
| `lem:geometry` | 2.9 | 2.4 |
| `def:transient` | 2.4 | 2.5 |
| `def:evidence` | 2.5 | 2.6 |
| `th:main` | 2.6 | 2.7 |
| `def:patterns` | 2.7 | 2.8 |
| `th:completion` | 2.8 | 2.9 |
| `ex:cross` | 5.5 | 8.1 |
| `cor:letters` | 6.4 | 7.5 |
| `lem:short` | 6.5 | 6.4 |
| `lem:fewsites` | 6.6 | 6.5 |
| `lem:powerbound` | 6.7 | 6.6 |
| `lem:decomp` | 6.8 | 6.7 |

All other numbers in the table are the current ones. Proposition 8.2
(`prop:secondhole`) is new and has no Lean witness. The language `{ε}` is now a target with defined size and thickness;
this case has not been compared with the Lean definitions.

The printed Theorem 2.7 is now a dichotomy. Part (a) is the operator bound,
`CharBound` in `theorem_2_6`, on the polynomial side. Part (b) gives the hard
family and the unavoidable word for operators and learners (`unavoidable_word`).
The upper bound for locking sequences, `LockBound`, and the statements
`RepBound` and `ForceBound` are no longer part of the printed theorem. The Lean
name `theorem_2_6` keeps the old number. This form has not been compared with the
Lean declarations beyond these names.

The printed Theorem 2.9 is now only the upper bound, the implication from the
condition to short completions. The former equivalent assertions on types of
words are no longer printed. `short_completions` still proves the former four.
Lemma 2.4(c) is the former first step of the proof of Corollary 3.6 and has no
Lean witness.

The reconstructed grammars now contain the rule `Ŝ → ε` when the data
contain `ε`, and rule (U) also allows equal names. A presentation is now an
arbitrary trim MCFG, possibly with empty components. The Lean proofs treat good
grammars, so they do not cover the new form of Theorems 2.7 and 2.9,
Lemma 2.4(a), Proposition 3.5, Corollary 3.6 and Section 5.2. The languages of the reconstructed grammars are unchanged. These
forms have not been compared with the Lean definitions.

Section 3 now uses only the conservative learner of TCS #1. The learner with an
update at the first repetition, which `P11.TextLearner.Machine.step` implements,
is no longer in the manuscript. The witnesses listed for 3.11 concern that
learner. Lemma 3.11 in its present form has not been matched to a Lean statement.

This section only translates numbers. Lean was not rerun, and the
statements reworded on 27 December have not been compared again with the
Lean declarations.

## Changes since checkpoint 324

Relative to [the earlier crosswalk](https://github.com/growupkuriyama-hub/Papers/blob/7e9d1a14d9cfbb8b97ce48b0b7655802af32380c/13_arity-and-positive-evidence/formalization/COVERAGE_DEC26.md)
for `ef899627`, Definition 2.5 makes identification more explicit and
the operator notation changes in Lemma 3.3, Proposition 3.10 and Lemma 3.11.
The Japanese Definition 2.2 also changes the term for a sentence tree.
The statements of Theorems 2.6 and 2.8 are unchanged.

The paragraph after Definition 2.5 now has a general proof in
[TextObstruction.lean](P13/TextObstruction.lean). It applies to arbitrary
learners and hypothesis types. The quantitative bound for the particular
learner in Theorem 2.6(c) is a separate result. Section 3 describes the
first repetition exception implemented by `P11.TextLearner.Machine.step`.

## Earlier changes on 26 December

Since the edition `7dc4ad0` of the [25 December crosswalk](COVERAGE_DEC25.md)

- the language equality of Section 3.1 became Lemma 3.2, so the former
  3.2 to 3.10 are now 3.3 to 3.11;
- Corollary 7.5 was removed. The part of Corollary 7.6 on samples and
  update time became Corollary 3.12;
- Example 5.5 also treats a nested context-free language;
- Lemma 2.9(b) states the first inequality without a symbol for the
  difference, and symbols were renamed (records
  [1](../research/notation-2026-12-26.ja.md),
  [2](../research/notation-2026-12-26b.ja.md),
  [3](../research/notation-2026-12-26c.ja.md),
  [4](../research/referee-check-2026-12-26.ja.md)).

Astra 6.3 wrote most of the new Lean files against `cd9debb` and `276e71c`.
The later changes up to `ef899627` rewrite the introduction and
name the condition of Definition 2.4 the commutation condition. They do
not change the mathematical content of any numbered entry.

The other entries state the same as before. The Lean files keep the older
names. Entries marked **new** were proved for this edition. [Checkpoint 324](checkpoints/324-dec26-complete-verification.md) records the previous build and audit.

| No. | Entry | Lean witness and scope |
| --- | --- | --- |
| 2.1 | `def:sub` | `SubAt`, `SubUpTo`, `typedEquiv`, `TupleContext`: positive components, separated holes, possibly empty outer pieces. |
| 2.2 | `def:mcfg` | `Rule`, `Ordered`, `NonAdjacent`, `CountedMCFG`, `Admitted`: ordered, non-adjacent, linear and nondeleting templates with nonempty components, and trim presentations. |
| 2.3 | `def:measures` | `CountedMCFG` (its `g`), `ShortPlan`, `ruleWeight`, `ThicknessLE`: size, least yields, least length at a rule, rule thickness. |
| 2.4 | `def:transient` | `MinimalIdeal`, `FibreCondition`. **new** `tc_iff_primitive` for the reformulation by one primitive word that follows the definition, with a shortest word of length at most the size of the semigroup; `tc_table_test` for a polynomial number of steps from the table and the letter images. The checked test uses products in the table. It does not certify each step of the printed minimal-ideal computation and product-automaton construction. |
| 2.5 | `def:evidence` | `Characteristic`, `IsText`, `TxtExOn`, `SemanticLock`, `cost`, `seqCost`, `ForceBound`. |
| 2.6 | `th:main` | **new** `theorem_2_6`, with the printed condition `FibreCondition`. **new** `fixed_operator_iff` and `fixed_learner_iff` give (b) and (c) for one explicit executable operator and its learner, fixed before the target and the grammar. |
| 2.7 | `def:patterns` | `Atom`, `Realizes`, `singleTypes`. |
| 2.8 | `th:completion` | `short_completions`: the count in (ii) runs over all words of transient type, slots carry single types, the pattern bound has no rank cap and (iv) is restricted to rank two. |
| 2.9 | `lem:geometry` | `addressed_node_intervals`, `corrected_geometry_short_witnesses`; `rule_least_length` for the inequality between the least lengths at a nonterminal and at its rules. |
| 3.1 | `def:operator` | `PrintedDerives`, `PrintedPositive`, `ordinary_printed_accepts_iff`, `ordinary_printed_uncapped_iff`; `Derives`, `Generates` for the word operator. |
| 3.2 | `lem:splits` | **new** `lemma_3_2`, both equalities, from `word_iff_native` and `word_iff_uncapped`. The uncapped grammar is represented with the length of the longest datum as cap. |
| 3.3 | `lem:sound` | (a) `same_language_under_used_names`; (b) `ordinaryCode_valid`, and `word_operator_sound`. |
| 3.4 | `prop:time` | `ordinaryRun_correct`, `ordinaryRun_steps`; `membership_polynomial` bounds the step count by c(D+n+1)^d for fixed fan-out and cap, and `word_operator_membership` specializes it to the word operator. Steps are list operations of the checked program, which builds the grammar as part of the query. |
| 3.5 | `prop:witness` | `ordinary_characteristic`, `witnessSet_cost`; `uncapped_characteristic`. For the word operator use `word_iff_native`. |
| 3.6 | `cor:internal` | `short_internal_classes`, `dec19_representative_quantifiers`. |
| 3.7 | `prop:ordinary` | `ordinary_linear_samples`, `quantitative_fixed_rank`. |
| 3.8 | `lem:binary` | `positive_binary_form`; `binary_form`: one start symbol, total size at most 152 times the source size, short yields. |
| 3.9 | `prop:binary` | `one_word_operator`: the operator is fixed before the hole bound, the target and the grammar; linear number of words and polynomial cost at every rank. |
| 3.10 | `prop:reduced` | `data_exact`, `uncapped_language_printed`, `printed_enlarged_valid`, `printed_uncapped_samples`. |
| 3.11 | `lem:texts` | `forces_inclusion`, `identifies`, `cheapest_repeat`. |
| 3.12 | `cor:quant-main` | `one_word_learner`, `word_learner_update`, `update_polynomial`; **new** `word_update_polynomial` and `tuple_update_polynomial` in the printed form; for MCFGs `ordinary_linear_samples`, `ordinary_locks_and_learns`, `ordinary_prefix_bound`. The lower bound of the former Corollary 7.6 is `unavoidable_word`. |
| 4.1 | `lem:weight` | `context_determines_weight`. |
| 4.2 | `lem:height` | `exists_annotated_height_bound`, `shortest_parse_height`. |
| 5.1 | `th:test` | `uniform_reduction_metered`, with its quadratic step count. |
| 5.2 | `completion:example:1` | `literal_transfer`. |
| 5.3 | `lem:savings` | `actual_postorder`, `postorder_savings`. |
| 5.4 | `lem:equal` | `records_for_unmarked_subtree`, `records_and_covers`, `unmarked_subtree_bound`. |
| 5.5 | `ex:cross` | `crossing_substitution`, `crossing_bad_fibre`, `crossing_not_generated_by_cfg`; **new**, for the nested language, `nested_substitution` for every number of holes, `nested_grammar_exact`, `nested_not_regular`, `nested_untyped_failure`. |
| 6.1 | `lem:minimal` | `minimal_cancellation`. |
| 6.2 | `lem:idem` | `idempotents_all`. |
| 6.3 | `lem:transientwords` | (a) `transient_words_bounded`; (b) `transient_classes_one_exp`, through `restricted_classes_one_exp`. |
| 6.4 | `cor:letters` | `all_letters_iff_local_group` for the one-hole condition; with `evidence_boundary` this gives the printed corollary. |
| 6.5 | `lem:short` | `repeated_cut_records` for the powers of primitive words and `interval_change` for the short change, with the printed number of records `recordCount`, by the printed steps: `prefix_not_shortened`, `records_repeat`, `repeated_record`. |
| 6.6 | `lem:fewsites` | `four_edge_paths`, by the printed steps: `edge_exists`, `many_paths`, `lowest_label`, `path_exchange`, `exchange_exponent`. Display (5) is `Tight.distinct`. |
| 6.7 | `lem:powerbound` | `path_window` and `path_power_bound`, with an explicit constant depending on the size of the semigroup and on the length of w. |
| 6.8 | `lem:decomp` | `shortest_slot_decomposition`, from the earlier `one_decomposition_shortest_only`; `path_slot_length` adds the length of one slot, using Lemma 6.7. |
| 7.1 | `lem:source` | `source_substitution`. |
| 7.2 | `lem:boundary` | `boundary_word`. |
| 7.3 | `lem:encoded` | `padded_substitutable`, `padded_literal_replacement` (take empty pads). |
| 7.4 | `lem:delete` | `positiveSubst`, `finite_state_intersection`, `characteristic_forced`, `lock_forced`. |

## Checked outside the numbered entries

| Passage | Lean witness |
| --- | --- |
| Sections 1.1, 1.2, 2.3 and 3.2, the languages W_n under two typings | `one_hole`, `two_typings`, `delete_U`, `forced_star`, `sample_card`, `sample_cost`, `sample_length`, `star_absent`, `characteristic_B`, `characteristic_tuple_B`, `delete_B_fails`, `two_holes_fail` |
| Section 2.4, after Definition 2.5 | `semantic_lock_exists` gives a semantic locking sequence for any nonempty language of encodable data identified by the learner. The extension may be empty. |
| Section 2.4, the bound f on the fan-out cannot be dropped | `grammar_exact`, `all_subsets` and `finite_obstruction`. The latter follows from `semantic_lock_exists` and `semantic_lock_exclusion`. The application is `not_learnable`. |
| Section 3.5, dependence on the order | `full_characteristic`, `early_has_two`, `early_misses_zero`, `learner_order` |
| End of Section 6, the length of a completion | `path_pattern_length`, with the printed bound |

## Scope

- The table matches statements. A Lean proof can follow another route
  than the printed one. For Lemmas 6.1, 6.3 and 6.5 to 6.7 it follows the
  printed route. In Lemma 6.6 the fringe lengths are counted up to the
  length of the whole word, at most 6b, where the text has 2b. Lemma 6.8
  uses an earlier proof with the same kind of records.
- In Lemmas 6.5 and 6.7 the minimality of the completion enters as a
  hypothesis on the slot (`IntervalMinimum`, `SlotMinimum`).
  `subtree_minimum` derives the first from the second for a whole subtree.
- Theorem 2.8 is proved in `short_completions` with a polynomial obtained
  by the earlier route, not through `path_pattern_length`.
- The comparison of the Lean statements with the printed ones was made by
  AI systems (Astra 6.3, Claude and ChatGPT). It has not been reviewed independently.
- Constants in Lean are explicit and sometimes larger than those in the
  text, for instance 152 in Lemma 3.8. The orders are the printed ones.
- Time means steps of the checked programs on lists, not running time
  on a machine. Computability of the operators is that of the Lean
  definitions and is not stated as a separate theorem.

## Not covered

- Other remarks in running prose, the conclusion, citations, and claims
  about other papers.
- The figures, the finite checks in `checks/`, and the bibliography.
- Entries and passages removed from earlier editions. Their Lean proofs
  remain, including `reduction_two_holes` and `reduction_one_hole` for the
  former Corollary 7.5. See the [25 December crosswalk](COVERAGE_DEC25.md).
