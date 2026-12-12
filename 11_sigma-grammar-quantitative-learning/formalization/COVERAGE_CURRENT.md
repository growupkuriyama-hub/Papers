# Current statement coverage: word-only manuscript

Baseline: [main ef1b731](https://github.com/growupkuriyama-hub/Papers/commit/ef1b731257bb9bdb37cd103b7308ef0afa2b5b9f).
The [recursive source inventory](checkpoints/word-only-sources-2026-12-12.txt)
pins the active English TeX (the baseline commit also contains the two PDFs).
This edition uses **transient** for a type outside the minimal ideal.
Result C here concerns **word typings**; it is not the archived result C
about tree signatures.

**17 of 17 proof-bearing numbered results in the pinned baseline** are
checked on the stated interfaces. For the later manuscript revision
`299f3926` (PR #440), the new simultaneous-return lemma and the complete
arbitrary-cut local-period argument are now checked. The
[revised Lemma 5.3 checkpoint](checkpoints/local-period-complete-lemma-5-3-2026-12-13.md)
gives `local_period_bound_from_lots` and `local_power_representative`.
The complete uniform degree 30 is now checked in the original grammar
budget, both for characteristic samples and semantic locking sequences.
See the [end-to-end degree checkpoint](checkpoints/local-period-uniform-evidence-degree-30-2026-12-13.md)
and `uniform_word_evidence_degree_30` / `evidence_degree_30_for_letter_types`. A partial entry, a definition, or a result from an earlier
tree manuscript does not count as checked. See the
[unrestricted-work-tape extension](checkpoints/standard-unbounded-logspace-2026-12-12.md), the
[bounded-work-tape extension](checkpoints/standard-work-tape-reductions-2026-12-12.md), the
[clock-layered reachability extension](checkpoints/standard-layered-reachability-2026-12-12.md), the
[companion operator and evidence checkpoint](checkpoints/companion-evidence-2026-12-12.md), the
[two-way logspace reduction checkpoint](checkpoints/transition-two-way-logspace-2026-12-12.md), the
[ordinal DAG-table output checkpoint](checkpoints/transition-dag-table-output-2026-12-12.md), the
[configuration graph checkpoint](checkpoints/transition-configurations-2026-12-12.md), the
[streamed certificate and counting checkpoint](checkpoints/transition-stream-counting-2026-12-12.md), the
[transition-input linear-time checkpoint](checkpoints/transition-linear-time-2026-12-12.md), the
[transition-input reduction checkpoint](checkpoints/transition-dag-reduction-2026-12-12.md), the
[arbitrary CFG local-lemma checkpoint](checkpoints/general-cfg-local-lemmas-2026-12-12.md), the
[executable Cayley-table decision checkpoint](checkpoints/cayley-table-decision-2026-12-12.md), the
[end-to-end learner update cost checkpoint](checkpoints/metered-word-update-2026-12-12.md), the
[list-work chart checkpoint](checkpoints/list-work-chart-2026-12-12.md), the
[executable letter observer checkpoint](checkpoints/executable-letter-observer-2026-12-12.md), the
[executable word learner checkpoint](checkpoints/executable-word-learner-2026-12-12.md), the
[word-span membership checkpoint](checkpoints/word-span-chart-2026-12-12.md), the
[exact upper-degree checkpoint](checkpoints/degree-exact-2026-12-12.md), the
[one-product representative checkpoint](checkpoints/degree-direct-slice-2026-12-12.md), the
[explicit-degree normalization checkpoint](checkpoints/degree-normalization-2026-12-12.md), the
[binary representative and classification checkpoint](checkpoints/binary-rep-classification-2026-12-12.md), the
[general binarization checkpoint](checkpoints/general-binary-2026-12-12.md), the
[fixed-alphabet lower-bound checkpoint](checkpoints/lower-witness-2026-12-12.md), the
[physical-exchange checkpoint](checkpoints/lower-physical-exchange-2026-12-12.md), the
[logical-exchange checkpoint](checkpoints/lower-logical-exchange-2026-12-12.md), the
[code-synchronization checkpoint](checkpoints/lower-code-sync-2026-12-12.md), the
[source-parser checkpoint](checkpoints/lower-source-2026-12-12.md), the
[polynomial-evidence checkpoint](checkpoints/polynomial-word-evidence-2026-12-12.md), the
[characteristic-sample checkpoint](checkpoints/word-characteristic-2026-12-12.md), the
[nullable and word-reconstruction checkpoint](checkpoints/nullable-word-2026-12-12.md) and the
[diagnostic checkpoint](checkpoints/word-diagnostics-2026-12-12.md).

| Result | Manuscript label | Status |
|---|---|---|
| Lemma 2.2 | `lem:transient` | CHECKED: all four equivalent conditions and the no-return assertion, in `MinimalIdeal.transient_idempotent`. A group corner means that every element of the corner monoid is a unit. |
| Lemma 2.5 | `lem:contract` | CHECKED: `GeneralCFG.Forest.contract_at` gives an actual derivation for arbitrary CFG right-hand sides and any admissible type set; `LexBest.noRepeatedKey` applies to every lexicographic minimizer and every branch. |
| Lemma 2.6 | `lem:augment` | CHECKED: `GeneralCFG.adding_representatives` preserves language and all realized pairs, restoring each new yield to an old yield of exactly its type and full syntactic distribution. This holds for arbitrary CFG right-hand sides. |
| Proposition 3.2 | `prop:sound` | CHECKED: `DirectWordRec.word_soundness_and_coverage` for the current word-factor CFG and the fresh-identity extension; label finiteness and monotonicity are also checked. This is not an executable reconstruction or time bound. |
| Theorem 3.3 | `thm:charsample` | CHECKED: `NullableBinaryCFG.characteristic_sample_word` for the direct word operator, including typed refinement, removal of unrealized/unreachable labels, exact representative thickness, parent-rule witness reuse, and both stated bounds. |
| Proposition 3.4 | `prop:text-learner` | CHECKED: syntactic convergence and cheapest-repeat locking with the executable membership test; the reference list update preserves the same learner and materializes its output grammar. `WordWork.Update.prefix_steps_with_grammar` gives a polynomial work bound in the text-prefix cost, in the specified list/RAM model including symbol-by-symbol word comparisons. This is not a bound on compiler-generated wall-clock time. |
| Lemma 3.5 | `lem:output-fibre` | CHECKED: `filterOutput_lang` and `filterOutput_positiveSubst` validate closure on the word grammar. The two exclusions are checked for arbitrary eligible operators/learners, not just `Wrec`. |
| Lemma 4.1 | `lem:word` | CHECKED: the literal partial parser, inverse on shaped stacks, first passage, complete-task domains, equivalence on every reachable stack for common endpoints, equality when either input is a single-letter power, and contextual substitution. |
| Theorem 4.2 (A) | `thm:fibre-lower` | CHECKED: the same-alphabet two-language witness, literal substitutability through both arbitrary cuts, finite CFGs with linear presentation size and ordinary thickness, singleton output-fibre deletion, and the indispensable word of length at least 2^n for every eligible characteristic sample and semantic locking sequence. See LowerEvidenceWitness.fixed_alphabet_lower_bound, CodeCertificate.grammar_bounds, char_forced and lock_forced. |
| Lemma 5.1 | `lem:algebraic` | CHECKED: `FibreCondition.idempotent_unique` and `FibreCondition.local_product_mem_minimal`, including the threshold `|S|+1` for an arbitrary local product. |
| Theorem 5.2 (B) | `thm:fibre-upper` | CHECKED (classification and explicit upper degree): `commutative_fibre_classification` assembles all three clauses. The positive argument controls the original rule-plus-symbol size and thickness for arbitrary finite CFGs and uses the direct word operator and first-repeat learner with the executable membership test. The negative argument refutes any polynomial bound for arbitrary operators, and even the binary representative statistic is exponential for the normalized witness. The earlier degree is checked by `GeneralCFG.explicit_word_evidence_degree`: `3*d_s+4` in the original size-plus-thickness budget. `GeneralCFG.executable_word_evidence_degree` discharges the membership interface for that degree, and `GeneralCFG.evidence_degree_for_letter_types` uses the executable finite letter-image input. The revised proof checks the typing-independent exponent 30 through
`GeneralCFG.uniform_word_evidence_degree_30`, with degree 28 for representatives.
`GeneralCFG.evidence_degree_30_for_letter_types` uses the executable typing input.
The verified source-level update cost is recorded under Proposition 3.4. |
| Lemma 5.3 | `lem:fibre-sentinels` | REVISED proof CHECKED: `local_period_bound_from_lots` and `local_power_representative`. The original baseline was also CHECKED: `BinaryCFG.many_sentinels_log` (also `many_sentinels`) and its uniform finite-type parameters; the stated bound `j ≤ c Γ0^{d_s}`, `Γ0 = N+τ̄+2`, is `manySentinelCostLog_degree` (`HasDegree` is exactly `≤ c(n+t+2)^d`). The proof does not require the type map to be onto, and, like the revised Appendix C, does not choose best pure derivations consistently. |
| Proposition 5.4 | `prop:minimum-reduction` | CHECKED: `BinaryCFG.LiteralExtension.minimum_reduction`. Since 2026-12-13 the manuscript uses the same intrinsic argument (Step 1 = `finite_left_stable`, `common_right_anchor`, `exists_neutral_interval`) and states the same constant `(1+4|K|^2 N|S^♯|)T` as `minimumCost`. The Lean conclusion gives the distribution representative; that it is a yield of `G^+` is in the proof (a `Deriv G R` yield), not in the exported statement. |
| Corollary 6.1 (C, semigroup side) | `cor:semigroup-level` | CHECKED: `localGroup_iff_every_finite_typing_polynomial` transfers the algebraic equivalence to evidence. `exists_onto_typing_without_polynomial_evidence` gives the negative typing on every alphabet of size at least `|S|+1`. |
| Proposition 6.2 (C, table input) | `prop:fibre-test` | CHECKED: `Cayley.short_failure_certificate` proves the exact `2 * |S|` bound for both positive words. `Cayley.tableDecision_letter_input` verifies the oracle-free table decision, with `Cayley.tableDecision_polynomial` bounding its elementary list/table work by `200 * (|S| + |Sigma| + 2)^5` on duplicate-free input lists. |
| Proposition 6.3 (C, transition input) | `prop:fibre-automaton` | CHECKED on the paper-local complexity interface: the graph criterion and deterministic `O(|Q|^2 |Σ|)` indexed adjacency procedure are certified. `table_to_dag` and `dag_to_table` give the two uniform reductions between (F) and Boolean-matrix DAG nonreachability; ordinal cell emitters, scans, and explicit logarithmic bit envelopes are checked. The supplementary work-tape development verifies exact truncation of unrestricted runs, the generic machine-to-DAG reduction with a uniform bit bound, and [an explicit inductive-counting transition machine](checkpoints/counting-execution-machine-2026-12-12.md) on packed configuration graphs. The [finite controller layout](checkpoints/counting-controller-layout-2026-12-12.md) preserves all register capacities, has a uniform logarithmic-width bound, and implements nonacceptance of a fixed source program with a supplied accepting-space bound. A [decreasing rank](checkpoints/counting-controller-branches-2026-12-12.md) bounds every live branch by a polynomial number of indexed transitions, not only the accepting branches. The [four-symbol work-tape compiler](checkpoints/two-track-compiler-2026-12-12.md) constructs a fixed binary table with exact acceptance and a twofold cell overhead. Literal [binary-tape counter macros](checkpoints/two-track-counter-2026-12-12.md) implement increment, decrement, zero test, and reset with head restoration and exact arithmetic. The [fixed macro linker](checkpoints/two-track-link-2026-12-12.md) verifies first-exit dispatch and its acceptance converse. [Physical input seek](checkpoints/two-track-input-seek-2026-12-12.md) implements relative and absolute addressing with explicit end-marker and out-of-range behavior. The work-tape extension now initializes a bank from blank tape, verifies inter-register operations and reads actual adjacency bits of explicitly encoded graphs. The [indexed arc handoff](checkpoints/two-track-arc-advance-2026-12-12.md) has an exact first-return proof on a prepared bank. The [fixed binary countdown controller](checkpoints/two-track-countdown-walk-exact-2026-12-13.md) implements exact variable-length reachability on the explicit input. [Blank-start reachability](checkpoints/two-track-blank-walk-2026-12-13.md) includes parsing and allocation, an explicit logarithmic workspace and a polytime accepting witness. Its [framed subroutine](checkpoints/two-track-walk-return-bank-2026-12-13.md) preserves disjoint survey registers and restores the wider bank at every successful return. The [flagged physical survey](checkpoints/two-track-flagged-survey-2026-12-13.md) now verifies the exact checked count and query flag. The [returning census](checkpoints/two-track-census-return-2026-12-13.md) decides next-layer membership and final target absence on the prepared bank given the exact previous layer count. Its [universal caller frame](checkpoints/two-track-census-frame-2026-12-13.md) and [inner setup](checkpoints/two-track-round-prepare-2026-12-13.md) preserve the live outer registers. The [physical layer loop](checkpoints/two-track-layer-loop-2026-12-13.md) supplies the exact final-layer cardinality. The [compiled explicit-graph complement](checkpoints/two-track-prepared-complement-2026-12-13.md) then reads the real target from the input header and decides nonreachability from the prepared census bank. The [blank-start implementation](checkpoints/two-track-blank-complement-2026-12-13.md) removes the initial-bank assumption and gives an explicit logarithmic physical tape bound. It applies to source-machine configuration graphs if the literal matrix is supplied as input. Evaluating the implicit configuration-graph input directly on the original source input, and composing that evaluator with the fixed binary verifier, remain open. |
| Corollary 7.1 | `cor:tcs1-operator` | CHECKED: `Companion.recGrammar` independently represents the literal rules of the companion v5 Section 4.1. Its language agrees with the quotient grammar on every finite dataset, so exactly the same characteristic sets transfer. `fibreCondition_iff_raw_budget` and `fibreCondition_iff_encoded_budget` give both cost conventions, including the universal lower bound; `first_repeat_companion_lock` verifies the supplementary locking observation, not the companion conservative learner. |

**2026-12-13, Lemma 5.3 and Proposition 5.4 made explicit.** Both statements now give explicit bounds; the proof of Proposition 5.4 follows the Lean argument instead of Rees coordinates, and Appendix C is split into Claims 1–7. Numbering is unchanged. See `research/revise-5.3-5.4-2026-12-13/`.

**2026-12-12, lower-bound appendix revision.** Lemma 4.1 (ii) is now stated as the
dichotomy checked by `LowerSourceParser.common_endpoints`; Theorem 4.2 now states
`longWord_length` and the bounds of `grammar_bounds` explicitly. The proofs moved to
Appendix B (Steps 1–7 and Lemma B.1 `lem:code`); the mathematics is unchanged, so the
two CHECKED rows above still apply. The Step/Claim-to-Lean table is in
`research/lower-appendix-2026-12-12/REVIEW_in_body_proposal.md`.

Earlier reports and the proof modules for previous editions remain
available. In particular, see the
[2026-12-11 run-cover checkpoint](checkpoints/outside-run-cover-2026-12-11.md)
for the unconditional representative bound, and
[historical coverage](COVERAGE.md) for the tree editions.
