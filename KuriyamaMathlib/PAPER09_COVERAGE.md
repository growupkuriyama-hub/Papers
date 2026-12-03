# Paper 09 — declaration coverage, phase 92

Manuscript main commit `2d58e048d95b8d84658491e2ba285cb338d090b8`,
TeX blob `2204a7609a9ad6956ffd6718b1c0a94713041612`.
Lean baseline: #505 (46570594928), commit 5637099, both jobs SUCCESS, including full library build, root real-root audit, finite deleted-language Algorithm 3 identification and joint exponential data-length audit. Phase 92 changes below are candidates pending their own CI.
This is a declaration-level inventory, not a claim of exact equivalence of every
manuscript statement and the Lean statement. The names below were located in
the imported audit files or newly written source; exact hypotheses still
need a final statement-level review. All declaration names are relative to
KuriyamaMathlib, with BD = BracketedDoubling.

| Manuscript label | Lean declaration(s) / audit | Status / remaining scope |
|---|---|---|
| lem:clark | closure_product_subset; rhsSet_closure_subset | Audited core |
| lem:reach | reaching_context_sound | Audited core |
| fact:ky | addKernelRules_closure_eq; LearningAudit; strict witness audits | External cited results; not all general KY learning theorems reproduced |
| lem:product | allowed_yield; allowed_language; allowedRules_finite | Audited core; verify exact allowed-type instantiation |
| lem:typed-galois | typed_polar_galois; typedClosure_idempotent; typed_closed_iff_frames; typed_subset_closure_iff | Audited core |
| lem:star | rhs_frames_insensitive | Audited core |
| prop:learners | stable_dual_sound; stable_primal_sound; dual_run_sound; primal_run_sound; finiteDual_presentation; primalStage_presentation | Audited run/candidate semantics; compare exact hypotheses |
| lem:reduction | typed_kernel_reduction_semigroup; typed_kernel_spp_iff | Audited core |
| lem:nodes | BD.Tree.locate_slot; BD.Tree.prefix_rigid; BD.fullLanguage_replace | Audited core |
| prop:deletion-upper | BD.fullLanguage_singleton_kernel; BD.fullLanguage_singleton_frame; BD.markedGrammar_frame_presentation; BD.markedGrammar_semigroup_strong_one_kernel; BD.markedGrammar_untyped_kernel_spp; BD.markedGrammar_kernel_length_attained | Audited core |
| prop:untyped-frames | BD.frameGrammar_presentation; BD.frameRules_named_lower_frame; BD.frameRules_named_start_frame | Existing exact presentation audited; explicit named-context statements added in phase 92, pending CI |
| lem:capture | grammar_kernel_capture | Audited core |
| lem:one-word | one_word_deletion_capture; BD.rightmost_capture | Audited core |
| thm:general-lower | general_kernel_lower_bound | Audited core |
| thm:deletion | BD.deleted_kernel_lower_bound; BD.deleted_typed_kernel_lower_bound | Audited core |
| prop:culminative | BD.oneMarkLanguage_minimum; BD.oneMark_kernel_lower; BD.oneMark_typed_kernel_lower; BD.oneMark_untyped_frame_lower; BD.oneMark_typed_frame_lower; BD.oneMarkRules_initial_language; BD.oneMarkProductions_card; BD.oneMarkRules_rhs_bound; BD.oneMarkRules_rhs_attained; BD.oneMarkRules_strong_frame; BD.oneMarkRules_strong_kernel; BD.oneMarkKernelWord_max_attained; BD.oneMarkFrame_length; BD.markNT_card | Independent audits SUCCESS #471, standard axioms only. Integrated phase 86; full integration SUCCESS #474. |
| prop:one-kernel | singleton_prefix_compression; singleton_prefix_separator; reverse_grammarLanguage; reverse_singleton_spp; singleton_suffix_compression; singleton_short_frames_eq; boundedSingletonFrames_finite; singleton_short_frame_spp; singleton_short_typed_frame_spp; singleton_frame_parameter_bound | All 19 axiom-dependency entries SUCCESS #474; only standard axioms, no sorryAx. Final root integration SUCCESS #475/#480. |
| lem:rec-kernel | rec_kernel_spp; fullRec_kernel_spp; sampleFactors_card | Audited core; verify exact statement/count packaging |
| cor:rec-data | BD.rec_data_lower_bound; BD.fullRec_data_lower_bound; BD.rec_characteristic_lower_bound | Audited core |
| cor:primal-data | BD.primal_convergence_bound; BD.primal_convergence_sharp_bound; BD.primal_sharp_polynomial_bound | Exact sharp integer bound and polynomial comparison SUCCESS #480 (standard axioms only). Real-root audit SUCCESS #485 (standard axioms only); root import verified in #505. |
| prop:dual-refutation | BD.untyped_dual_convergence_bound; BD.typed_dual_convergence_bound | Audited run bound |
| Algorithm 3 paragraph following prop:dual-refutation | BD.extended_short_start_long_additional; BD.extended_additional_pool_bound; BD.extended_theorem8_hypotheses | Audited in #421/#423; strict-order wrapper and three-block implication audited #440; phase 91 generic conditional correctness bridge audited #490 and integrated in #505; BD.extended_deleted_identifies and BD.extended_short_start_identifies_long_additional focused CI SUCCESS #505; root imports of their audit modules added in phase 92, pending CI; general published theorem and cardinality guarantee external |
| prop:duality | observation_duality_classes; typed_kernel_coarsen; veryWeakKernel_to_weak_finite; veryWeakFrame_refine; strongFrame_refine | Audited class-level core |
| prop:strict-context | ContextWitness.frame_strict_strong; ContextWitness.frame_strict_veryWeak | Audited core |
| prop:strict-kernel | KernelWitness.kernel_strict; KernelWitness.LK_not_fine_veryWeak | Audited core |
| prop:weak-not-preserved | WeakFCPWitness.weakFCP_nonmonotone_full | Audited full counterexample |
| prop:ideal | ideal_language; ideal_frame_spp; ideal_frame_strong; ideal_finite_frame_presentation; ideal_nt_card; ideal_rhs_bound | Audited core |
| prop:mark-total | BD.markedGrammar_total_upper; deleted_kernel_total_length; deleted_typed_kernel_total_length | Audited integer inequalities |
| thm:general-gap | general_gap | Audited core |
| lem:marked-node | BD.marked_node_context_bound; BD.marked_node_yield_bound | Audited core |
| lem:mixing | BD.path_mixing | Audited core |
| thm:frame-total | BD.frame_production_lower_bound; BD.frame_total_length_squared; BD.untyped_frame_total_length_squared | Audited integer inequalities |

Both propositions between thm:deletion and the learning section now have successful independent audits. The singleton-compression root integration and exact primal integer bound are verified. The real-root independent audit succeeded #485 and root integration succeeded #505. Manuscript-wide hypothesis review and external identification theorem interfaces remain. The external cited results and source-level cardinality guarantee are not claimed as fully formalized. Author-copy PDF text checked in phase 89; screenshot cache misses. See PAPER09_SOURCE_INTERFACES.md for exact scope and the verified finite-target correctness bridge (#490) and concrete M_n identification and joint lower bound (focused CI #505 SUCCESS). Do not report Paper 09 as completely formalized.

## Phase 93 supplementary claims (candidate, CI pending)
- rem:Ln-sU: generic typed initial kernel witness and per-fibre minimum; concrete clean-word necessity and length lower bound (finite-language assumption explicit). The other small presentations in the remark remain to be checked.
- ex:flat(ii): explicit flat language, last-letter replacement, capture, finiteness, untyped kernel bound and integer squared total-length bound. Typed reduction/real root packaging and ex:flat(i),(iii) remain.

## Phase 94 (CI candidate)
- Phase 92 full CI #506 SUCCESS; Phase 93 #507 focused SUCCESS, build failed in FlatDeletion (reserved identifier and length simplification), but TypedKernelFiberMinimum module compiled successfully. No claim of root audit for that module yet.
- Renamed flatPrefix, repaired length simplification, added typed reduction and exact real square-root wrappers for ex:flat(ii). All new code pending CI. ex:flat(i),(iii) remain.

## Phase 95 (CI candidate)
- ex:flat(i): exact source grammar with separate initial symbol; tag cancellation, payload splitting, language equality, named singleton frames, context/RHS bounds and start-absence. Observer ideal instance, explicit production length and ex:flat(iii) still outstanding. Phase 94 CI was still running when this candidate was authored.

## Phases 96–107 (2026-12-02): results new in the IJFCS version

Labels below are those of the IJFCS manuscript (main `4407a92` and later); they have no JoLLI-era counterpart.

| Manuscript label | Lean declaration(s) / audit | Status / remaining scope |
|---|---|---|
| thm:principal (Thm 4.7) | kernel_prefix_separator; kernel_suffix_separator; kernel_short_separator; kernel_short_frames_eq; principal_short_frame_spp; closure_principal_iff; kernel_principal_short_frame_spp; typed_kernel_principal_short_frame_spp; principal_frame_parameter_bound (CFG/KernelContextCompression, Paper09/PrincipalContextAudit) | Focused CI #510 SUCCESS, standard axioms only (propext, Classical.choice, Quot.sound). Kernels may have several words; only their lengths are bounded. |
| prop:nonprincipal (a) (Prop 4.8(a)) | NonPrincipal.VRules_language; NonPrincipal.nonprincipal_kernel_spp; NonPrincipal.nonprincipal_parameters (Paper09/NonPrincipalGrammar, NonPrincipalGrammarAudit) | Focused CI #514 SUCCESS. `|N| = 4n+7` is by inspection of `VNT n` (no card lemma). |
| prop:nonprincipal (b) (Prop 4.8(b)) | NonPrincipal.nonprincipal_context_lower_bound; NonPrincipal.nonprincipal_same_grammar_frames (Paper09/NonPrincipalFamily, NonPrincipalAudit) | Focused CI #513 SUCCESS, standard axioms only. Strengthened: every grammar for V_n with S → A C, A → a₁ | a₂, C → k₁ | k₂ (S initial). |
| prop:nonprincipal (c) (Prop 4.8(c)) | NonPrincipal.ptr_parse; NonPrincipal.ctxF_easy; NonPrincipal.ctxF_parse; NonPrincipal.WRules_language; NonPrincipal.W_context_closed; NonPrincipal.nonprincipal_inlined_presentation (Paper09/NonPrincipalInlined, NonPrincipalInlinedAudit) | Focused CI #516 SUCCESS (phase 102). `|N| = 4n+6` is by inspection of `WNT n`. |
| lem:capture-left (Lemma 6.9) | LeftCaptureCondition; kernel_capture_left; left_edge_bound; boundary_prefix_bound_left; left_capture_kernel_bound; left_capture_typed_kernel_bound; left_edge_budget; boundary_prefix_budget_left; left_capture_production_budget; left_capture_total_length (CFG/LeftCaptureLowerBound, CFG/LeftCaptureBudget, Paper09/LeftCaptureTotal) | Focused CI #512/#513 SUCCESS, standard axioms only. Product size `|R| ≤ 2ρ|N|max(κ,1)` and total length `2|R| ≤ total²`. |
| thm:tagged (b) (Thm 6.10(b)) | TaggedDoubling.taggedLanguage; tagged_left_capture; taggedLanguage_left_capture; tagged_kernel_lower_bound; tagged_typed_kernel_lower_bound; tagged_kernel_total_length; tagged_typed_kernel_total_length (Paper09/TaggedFamily, Paper09/LeftCaptureTotal) | Focused CI #512/#513 SUCCESS, standard axioms only. `L^ζ_i` is `deletedLanguage i`. |
| thm:tagged (a) (Thm 6.10(a)) | TaggedDoubling.TRules_language; tagged_strong_one_context; tagged_context_spp; tagged_parameters (Paper09/TaggedPresentation); tProductions_iff; tagged_total_length (Paper09/TaggedTotal) | Focused CI #517 and #519 SUCCESS (phases 103–104b). Exact total length, stated as `total + 19 = 2n² + 42n`. |
| rem:Hn-total | TaggedDoubling.markProductions_length; markProductions_length_paper; markKernel_length; markedGrammar_kernel_total_length; markKernel_finset_eq (Paper09/TaggedTotal, Paper09/HnTotal) | Focused CI #519 and #522 SUCCESS. Productions `28n-22`, kernel words `3·2^n+n²+2n-3`, total `3·2^n+n²+30n-25` (stated without subtraction). |
| cor:capture-total | general_kernel_total_length (untyped); general_typed_kernel_total_length (typed, Paper09/HnTotal) | Focused CI #522 SUCCESS. Integer form `4|R| ≤ total²`. |

Phase 96 also repaired the two elaboration errors of `Paper09/FlatFramePresentation` from CI #509 (build job of #511 SUCCESS).

With phases 96–107, every numbered result of the IJFCS manuscript other than the cited fact:ky has a Lean declaration listed above or in the main table (earlier results under their JoLLI labels, see `09_typed-fcp-fkp/research/NUMBERING_2026-12-01.md`). Statement-level hypotheses were compared by hand for the IJFCS-new results; the learners and Kanazawa's Algorithm 3 keep the scope described in PAPER09_SOURCE_INTERFACES.md.

## Phases 108–112 (2026-12-03): remaining parts of rem:Ln-sU, ex:flat and rem:ideal-examples

| Manuscript label | Lean declaration(s) / audit | Status / remaining scope |
|---|---|---|
| ex:flat (iii) (Example 6.8(iii)) | terminalRule_exists; TerminalWitness.node_yield; TerminalWitness.mix; FlatDeletion.language_replace_b; zword_mem; flat_node_context_bound; flat_frame_production_lower_bound (typed, `obs a = obs b`) and its untyped form; flat_frame_total_length_squared (`4·2^n ≤ total²`) and its untyped form; flat_frame_real_root (Paper09/FlatFrameLowerBound, FlatFrameAudit) | Focused CI #527 SUCCESS, standard axioms only. Code = (production, position of b, length of the right outer context); `2^n ≤ (ℓ+1)·Σ|α|`. |
| ex:flat (i), observer part | flatObs (s♭); flatObs_ideal; flatFrame_forces; flat_untyped_part; flatIdeal_language; flatIdeal_strong; flatIdeal_production_length; flatIdeal_frame_length; flat_ideal_presentation; generic allowed_production_length_bound, typedLiftSet_card (Paper09/FlatIdealPresentation, FlatIdealAudit) | Focused CI #527 SUCCESS, standard axioms only. Via Prop ideal (`ideal_frame_strong`, `ideal_language`, `ideal_eq_delete`). Explicit bound: productions `≤ 8(2n+4)(n+4)`, contexts `≤ 2(n+2)(n+3)`, total `≤ 18(n+4)²`; one context per nonterminal, of length `≤ n+2`. |
| rem:ideal-examples (Remark 6.2) | levelRules_last_absent; markWordObs; markWordObs_ideal; markFrame_forces; level_exact_frames; markIdeal_language; markIdeal_strong (first instance: G_n, s_U, I = {ζ}, gives M_n); tObs (t(w) = min(#◁(w),2)); tObs_ideal; binary_frame; t_exact_frames; t_forces; tCtx_length; tIdeal_language; tIdeal_strong (second instance, n ≥ 3, contexts ≤ 2n+1) (Paper09/IdealExamples, IdealExamplesAudit) | Focused CI #529 SUCCESS. The useless nonterminals of the first instance are kept (they have empty languages). |
| rem:Ln-sU (1) | closure_singleton_level; level_frame; markLnRules (lem:product with s_U); markLn_strong; markLn_strongFrame; markLn_presentation (Paper09/LnRefinements, LnRefinementsAudit) | Focused CI #527 SUCCESS. s_U-typed strong 1-FCP for L_n with contexts `unaryFrame (n-i)` of length `≤ 2n`; `≤ 3(n+1)` nonterminals, `ρ ≤ 4`, productions of total length `≤ 135(2n+1)`. |
| rem:Ln-sU (2) | parityObs; parLnRules; parKernel (`u_i` / `[u_{i-1}u_{i-1}]`); parLn_strong; parLn_strongKernel; parLn_presentation | Focused CI #527 SUCCESS. Strong 1-FKP (typed by length mod 2) for L_n; `≤ 2(n+1)` nonterminals, `ρ ≤ 4`, productions of total length `≤ 40(2n+1)`, kernels of length `≤ 4n+1`. |

With phases 108–112 the remaining claims of rem:Ln-sU, ex:flat and rem:ideal-examples are formalized; every theorem, lemma, proposition, corollary, remark and example of the IJFCS manuscript except the cited fact:ky has a Lean counterpart. rem:rec-data (Remark 7.4) states no new mathematical claim: it compares cor:rec-data with a cited result and records an open question.
