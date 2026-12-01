# Paper 09 — declaration coverage, phase 91

Manuscript main commit `2d58e048d95b8d84658491e2ba285cb338d090b8`,
TeX blob `2204a7609a9ad6956ffd6718b1c0a94713041612`.
Lean baseline: #480 (46563860316), full build and focused audit successful, including root integration of singleton compression and independent sharp primal integer audit.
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
| prop:untyped-frames | BD.frameGrammar_presentation | Audited exact presentation |
| lem:capture | grammar_kernel_capture | Audited core |
| lem:one-word | one_word_deletion_capture; BD.rightmost_capture | Audited core |
| thm:general-lower | general_kernel_lower_bound | Audited core |
| thm:deletion | BD.deleted_kernel_lower_bound; BD.deleted_typed_kernel_lower_bound | Audited core |
| prop:culminative | BD.oneMarkLanguage_minimum; BD.oneMark_kernel_lower; BD.oneMark_typed_kernel_lower; BD.oneMark_untyped_frame_lower; BD.oneMark_typed_frame_lower; BD.oneMarkRules_initial_language; BD.oneMarkProductions_card; BD.oneMarkRules_rhs_bound; BD.oneMarkRules_rhs_attained; BD.oneMarkRules_strong_frame; BD.oneMarkRules_strong_kernel; BD.oneMarkKernelWord_max_attained; BD.oneMarkFrame_length; BD.markNT_card | Independent audits SUCCESS #471, standard axioms only. Integrated phase 86; full integration SUCCESS #474. |
| prop:one-kernel | singleton_prefix_compression; singleton_prefix_separator; reverse_grammarLanguage; reverse_singleton_spp; singleton_suffix_compression; singleton_short_frames_eq; boundedSingletonFrames_finite; singleton_short_frame_spp; singleton_short_typed_frame_spp; singleton_frame_parameter_bound | All 19 axiom-dependency entries SUCCESS #474; only standard axioms, no sorryAx. Final root integration SUCCESS #475/#480. |
| lem:rec-kernel | rec_kernel_spp; fullRec_kernel_spp; sampleFactors_card | Audited core; verify exact statement/count packaging |
| cor:rec-data | BD.rec_data_lower_bound; BD.fullRec_data_lower_bound; BD.rec_characteristic_lower_bound | Audited core |
| cor:primal-data | BD.primal_convergence_bound; BD.primal_convergence_sharp_bound; BD.primal_sharp_polynomial_bound | Exact sharp integer bound and polynomial comparison SUCCESS #480 (standard axioms only). Real-root audit SUCCESS #485 (standard axioms only); root import phase 89, integration pending. |
| prop:dual-refutation | BD.untyped_dual_convergence_bound; BD.typed_dual_convergence_bound | Audited run bound |
| Algorithm 3 paragraph following prop:dual-refutation | BD.extended_short_start_long_additional; BD.extended_additional_pool_bound; BD.extended_theorem8_hypotheses | Audited in #421/#423; strict-order wrapper and three-block implication audited #440; integration pending; phase 91: generic conditional correctness bridge audited #490, root import pending; BD.extended_deleted_identifies and BD.extended_short_start_identifies_long_additional CI pending; general published theorem and cardinality guarantee external |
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

Both propositions between thm:deletion and the learning section now have successful independent audits. The singleton-compression root integration and exact primal integer bound are verified. The real-root independent audit also succeeded #485; root integration pending. Manuscript-wide hypothesis review and external identification theorem interfaces remain. The external cited results and source-level cardinality guarantee are not claimed as fully formalized. Author-copy PDF text checked in phase 89; screenshot cache misses. See PAPER09_SOURCE_INTERFACES.md for exact scope and the verified finite-target correctness bridge (#490) and candidate concrete M_n identification and joint lower bound (CI pending). Do not report Paper 09 as completely formalized.
