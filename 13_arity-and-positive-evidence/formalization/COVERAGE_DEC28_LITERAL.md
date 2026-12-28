# Paper 13: crosswalk for the edition at `a5115ff`

Source edition: **`a5115ff1`** (28 December 2026, evening). It has 40 numbered entries. Proposition 3.7
(fixed rank) was absorbed into Corollary 3.11, so the former 3.8 to 3.12 are now 3.7 to 3.11.

[COVERAGE_DEC28.md](COVERAGE_DEC28.md) treats the text at `6478503d`. A comparison of all numbered
statements between the two editions gives:

- **Reworded or new:** Definition 2.1(b)(c), Definition 3.1 (the relation ≈), all of Section 3.2
  (G^M, ω_≡, χ_≡, Wit_≡), Proposition 3.5, Corollary 3.6, Corollary 3.11.
- **Shortened only:** Definition 2.2, Lemma 2.4(a), Lemma 6.3. The former part (b) of Lemma 6.3 is now a remark.
- **Unchanged up to wording or letters:** all others. Their witnesses in COVERAGE_DEC28.md remain valid.

A later revision (#1050) changed no claim: Lemma 7.4 states the hypothesis that the smaller language is
nonempty before both conclusions, and the bound after Proposition 3.8 lost a redundant factor.

## Entries that changed

All names are in `P13.Printed`. Tuples are lists of words, and contexts are the lists v₀,…,v_d.

| No. | Entry | Lean witness |
| --- | --- | --- |
| 2.1 | `def:sub` | `IsContext`, `dist`, `Equiv` for all tuples of words, empty components included; `Sub` and `Promise` restrict only nonempty tuples. `sub_iff`, `promise_iff`: the same classes as `SubAt`, `SubUpTo`. Text after the definition: `word_congruence`, `empty_class`, `fill_empty_component`, `promise_with_empty`, `promise_without_empty`. |
| 3.1 | `def:operator` | `Approx` (≈_{K,s}) and the grammars `MRecCap`, `MRecAll` with nonterminals Ŝ and ⟦x⟧ and the rules (S), (U), (D); `Rec` for the word operator. `child_observed`: the tuples in (D) are observed. `capped_language`, `uncapped_language`, `rec_language`: the languages are those of the executable operators. |
| 3.2 | `lem:splits` | `lemma_3_2`, by the printed proof, for every set K. |
| 3.3 | `lem:sound` | (a) `good_template_equiv`; (b) `mrec_sound`, `rec_sound`, by the printed proof. |
| 3.2, text | G^M | `tr` is tr_J by cutting, concatenating and omitting. `VM`, `PM` are V^M, P^M. `yields_eq` is (∗). (i): `refined_language`, `refined_rules`, `refined_letters`. (ii): `symbol_context`, `symbol_class`. `refined_rule_depends`: a rule depends only on σ, J and the types of the children. `symbol_count`: at most 2^{f-1}(\|M\|+1)^f symbols for each nonterminal. `good_symbols`, `good_rules`: for good rules J = ∅ and the rule is A^t → ρ(B₁^{t₁},…,B_k^{t_k}). |
| 3.5 | `prop:witness` | `omega`, `chi`: the shortest elements, first in lexicographic order. `Wit` is the set (1). `witness_characteristic` for MRec_{f,s}, MRec^{≤c}_{f,s} and Rec_s; `wit_length` is the printed length bound. |
| 3.6 | `cor:internal` | `short_representatives`, for ω_≡ and χ_≡. |
| 3.9 | `prop:reduced` | `reduced_printed`, for K ↦ MRec_{f,s}(K ∪ nf_s⁻¹(K)). |
| 3.11 | `cor:quant-main` | `update_samples` for Rec_s and MRec^{≤c}_{f,s}; `witness_samples`, `wit_count`: Wit_≡ itself has O(\|G\|) words. Identification and update time as before (`General.conservative_learner`, `Conservative.update_time`). |
| 2.7 | `th:main` | As before; `mainOperator_printed`: the operator of (a) has the languages of the printed grammars. `suffices_iff`: the sentence after the theorem. |
| 7.5 | `cor:letters` | `all_letter_assignments`, `two_holes_suffice`, now as one statement about polynomial evidence. |

## Running text

| Passage | Lean witness |
| --- | --- |
| Table in 1.2 and Prop. 8.2, {w#wᴿ} and {w#w}. Part (b) names {w#wᴿ} since a later revision of 28 December | (b) `palindromesOver_one_hole` for words over any set of letters without #; (a) `palindromes_no_typing`, `copies_no_typing` |
| Section 2.2, the grammar with empty components | `EmptyParts.yields`, `second_empty`, `language`, `long_sentence`; `trim`, `thickness` (at most 6n+4), `size_linear` (at most 17n+9). Elimination, in G^M for every typing: `copy_yields` (a copy of A_n for an empty second component derives only w_n^*), `copy_rule` (the rule S₀ → (x₁#)(A_n') yields only w_n^*#), `copy_exists`, `copy_length` (3·2ⁿ-1) |
| Section 3.2, "Why equivalent tuples?" | `Shorter.all_words`, `only_yield`, `yield_length` (2ⁿ), `representative` (ω_≡ is the letter a); `trim`, `thickness` (at most n+2), `size_linear` (at most 8n+16) |
| Section 7.5, s_U and s_B | `semigroup_does_not_decide` |
| Introduction, the sentences c and acb | `clark_eyraud`: Rec_s of the two sentences generates {aⁿcbⁿ} for the trivial typing; `two_sentences`: for every typing with s(c) = s(acb). `centered_one_hole`: the language is substitutable |
| Section 1.1, the grammar of {a^{2ⁿ}} | `Power.lang_eq`, `size_linear` (at most 6n+3), `thickness` (exactly 2ⁿ), `sample_cost` (2ⁿ+1), `no_size_bound` (no polynomial in \|G\| suffices) |
| Section 1.1, the grammar of W_n | `Brackets.lang_eq`, `size_linear` (at most 13n+3), `thickness` (at most 4n+1), `long_word` (one word without ⌈, of length 3·2ⁿ-2) |
| After Definition 2.5, the algorithm for TC(s) | `tc_decision`, by the printed steps with at most (\|M\|+1)(\|M\|+2) product states |
| After Proposition 3.8, evidence without TC(s) | `witness_exponential`: the cost of Wit is at most 2^{C\|G\|}, for every typing, fan-out and rank, with C depending on s and f, as printed since the revision of 28 December (#1050) |
| After Lemma 6.3 | `tc_iff_growth`, `minimal_ideal_formula` |
| Section 7.5, rank one | `witness_linear`: cost at most C\|G\|³ for every typing. This proves the bound quoted from TCS #1, Theorem 8.3, for Wit_≡ |
| LI ∨ Grp | `join_local_group`, `join_not_necessary` |
| After Prop. 8.2, MIX | `mix_not_context_free`. `Mix.lang_eq`: an MCFG of fan-out two and rank two generates MIX (Salvati's theorem). `Mix.mix_target`: for every typing and every number of holes MIX is in C_{2,h} and not in C_{1,h} |
| Conclusion, the table | `conclusion_table`: the four strict inclusions, C_{1,1} and C_{2,2} incomparable, TC(s_set) fails. `cls_identifiable`: C_{f,h} is identifiable for f ≤ h and every typing. `two_one_not_identifiable`: C_{2,1} is not, for every typing |

W_n under two typings, L_*, the primitive roots and semantic locking sequences: see COVERAGE_DEC26.md.

## Differences that remain

- The template ρ of a rule in P^M is computed by one recursion from right to left (`General.template`)
  that deletes, merges and renumbers. The text describes these as separate steps.
- Time means list operations of the checked programs. Computability is that of the Lean definitions.
- The constants of Section 5.2 are slightly larger, as in COVERAGE_DEC28.md.
- The proofs of 3.6 and 3.11 go through the earlier modules.

## Not checked in Lean

- History, motivation, open questions and the comparison with other papers.

The match between prose and Lean was made by an AI and has not been reviewed independently.
