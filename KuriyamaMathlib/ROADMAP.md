# Formalization roadmap

Status meanings: ARCHIVED = historical upstream verification record; BOOTSTRAP = source written, build and statement audit pending; TODO = not formalized here; OPEN = unresolved mathematical question, not a proof task.

| Track | Target | Status |
|---|---|---|
| 01 | v88 CFG proof library, reconstruction, CYK, Gold convergence, bounds | ARCHIVED; imported, integration build pending |
| 01 | current manuscript, semigroup/fresh identity, BUNF and exact statement correspondence | TODO |
| Shared | polar operators and typed Galois connection (09 lem:typed-galois, partial) | BOOTSTRAP |
| Shared | semigroup evaluation, fresh empty value and observation refinement | BOOTSTRAP; extension monoid and multiplication proof TODO |
| 02 CFG | observation-relative substitutability | BOOTSTRAP |
| 02 CFG | LG upper bound and pseudovariety boundary; U1 typing classification; linear and quadratic lower bounds | TODO |
| 02 MCFG | arity-indexed syntax, named contexts, legacy working derivation semantics | BOOTSTRAP; copied historical foundation |
| 02 MCFG | all-fan-out LG results, thickness, characteristic data, regular-skeleton theorem and approved compendium results | TODO |
| 02 MCFG | op:fanout-two, research-only conjectures and partial bounds | OPEN / research ledger only; audit individually |
| 09 | individual typed frame/kernel generation | BOOTSTRAP |
| 09 | typed CFG refinement, closure-product identity, SPP and kernel reduction | TODO |
| 09 | strong/weak/very weak FCP/FKP, refinement inclusions and strictness, weak FCP counterexample | TODO |
| 09 | marked doubling family, one-word deletion, exponential kernel lower bound, Rec_s/MQ applications | TODO |

## First milestones

1. Make the full integration build green and commit lake-manifest.json; check declaration dependencies.
2. Define the exact fresh-identity semigroup extension and prove its relation to the historical 01 monoid observation. Align current 01 manuscript definitions and statements.
3. Share CFG derivation, normal forms, grammar size/thickness and characteristic-sample semantics between 01 and 02 CFG. Prove the fan-out-one correspondence to the MCFG layer rather than assuming it.
4. Port 09 typed Galois/closure-product/kernel-reduction lemmas and SPP semantics. Reuse 01's verified level-coded grammar family for the deletion construction after checking exact family equality.
5. Formalize 02 CFG LG and U1 results; then 02 MCFG core results and regular-skeleton classification with exact source labels.
6. Add executable examples and finite counterexample search, documented inputs, regression tests and a declaration index for future AI-assisted research.

For every port record: exact manuscript commit, label, declaration name, hypotheses, dependency list, proof/build status. Distinguish mathematical open questions from missing formalization.

## 09 phase 1 (2026-11-29)

Manuscript: Papers main commit fd3fe3ec18dfddd3478d13ea50b00caaee70fb07,
09 TeX blob c6ef28a9a53a3459e14da2648ae860383e4936bf (24 pages).
Baseline bootstrap CI run 46157134952 succeeded; new code needs its own build.

| Label | Shared declaration / remaining bridge |
|---|---|
| lem:clark | closure_product_subset, rhsSet_closure_subset (arbitrary mixed RHS) |
| lem:typed-galois | typed_polar_galois, typedClosure_extensive/mono/idempotent, typed_closed_iff_frames, typed_subset_closure_iff |
| lem:star | rhs_frames_insensitive |
| def:typed | freshMul, eval_append, rhsType, semigroup_ruleFiberConsistent |
| def:typed-props | individual category generation only; grammar-level hierarchy pending |
| lem:reduction | typed_kernel_reduction_semigroup (least-closed semantics); exact derivation bridge still to audit |
| lem:one-word | one_word_deletion_capture (general statement); concrete five-letter family pending |
| lem:capture | kernel_capture (local algebra); reaching-context/parse-tree occurrence bridge pending |
| thm:general-lower, thm:deletion, thm:frame-total | NOT formalized; need actual trees, minimality, splicing, coverage, counting |
| prop:duality and strictness, prop:learners, prop:ideal, cor:rec-data, cor:primal-data, prop:dual-refutation, total-length results | NOT formalized |

Important: the upstream v83 LevelTree family uses six letters and a different
shortcut constructor; it is not definitionally the five-letter family of 09.
Do not identify them. The common RHS and closure calculus is directly reusable.
No manuscript edits in this PR.

## 09 phase 2 (2026-11-29)

Main manuscript unchanged: TeX blob c6ef28a9a53a3459e14da2648ae860383e4936bf.
CI run 46161142270 compiled Distribution.Calculus, DeletionCapture,
Algebra.FreshIdentity, CFG.SoundPrefixedPoint, CFG.KernelReduction, and
CFG.TypedRules. The overall run failed because the leaf constructor in
BracketedDoubling.serialize resolved to Tree.leaf rather than Letter.leaf.
Fixed in bc7441ea6cfa9f2e7986ad1eee100a1d4ba8d54f; fresh audit pending.

New proof sources (CI not yet confirmed):

| Module | Claim / scope |
|---|---|
| CFG.LeastSemantics | least closed family is closed; restriction of SPP to typed fibres; typed weak closure SPP |
| CFG.ReachingContext | lem:reach for a rule-path with generated sibling yields; grammar-level kernel capture |
| CFG.KernelAugmentation | fact:ky(a) semantic augmentation, typed version for prop:duality(a), coarsening for (b) |
| CFG.CostDerivation | single inductive cost-indexed sentential-form derivations, equivalence with old least-closed semantics, minimum cost |
| CFG.FiniteLanguagePumping | finite-language positive-growth loop exclusion |
| CFG.KernelCoverBound | length bound from a genuine occurrence cover (conditional, not thm:general-lower in full) |

Remaining bridge for thm:general-lower: cost-indexed one-hole contexts and
replacement, exclude zero-growth repeats in minimum-cost derivations, derive
a prefix cover with at most rho * |N| pieces from that derivation, and handle
empty R/T. The cover inequality is now separated from those obligations.
Concrete family occurrence rigidity and suffix replacement, finite grammar
constraints and complete class-level statement of prop:duality remain pending.
The main theorem labels must not be reported as fully verified until these
bridges and axiom audits pass. No manuscript edits.

## 09 phase 3 (2026-11-29)

New proof sources, not yet confirmed by CI:

- CFG.CostContext: one-hole contexts with exact expansion cost; plugging;
  genuine repeated-label contexts contradict minimum cost in finite languages.
- CFG.DerivationCut: locate the RHS symbol carrying a terminal position;
  preserve exact sentential-form and cost decompositions, handle empty yields;
  compare list cuts.
- CFG.PrefixBlockBound: capture each nonterminal yield in a prefix-only block
  of an actual rule, charge at most max(kappa,1) per symbol.
- CFG.AncestorHistory: witnessed ancestor contexts; exclude revisiting a
  label, using finite-language pumping and minimum cost, not a path axiom.
- CFG.GeneralKernelLowerBound: source for the complete general bound
  |R| <= rho * card(N) * max(kappa,1), including empty suffix and prefix.
  Follows the first terminal of the suffix, using an unused-label budget;
  no cover hypothesis is assumed by the final theorem.
- Paper09.Audit: builds these modules and prints the axiom dependencies
  of the final theorem.

This is a proposed full Lean proof of thm:general-lower in the shared
least-closed semantics. It remains UNVERIFIED until CI succeeds and the
axiom audit is inspected. The preceding phase-2 modules also need their
build results. No changes to the manuscript.

Next: fix all CI errors before adding further proofs; prove the exact
five-letter node-occurrence/replacement lemma and instantiate the capture
condition for M_n, then thm:deletion (typed corollary by kernel reduction).

Latest-source reconciliation: main commit 787ab300714a7e9377613669ee7dc91de021eda7,
TeX blob a2c2bde0ef4f418680ee00ea026b89eab1f23fab (1923 lines).
Compared lem:typed-galois, lem:reduction, lem:capture, lem:one-word,
thm:general-lower and thm:deletion against c6ef28a. Only capture and
general-lower proof exposition changed (finiteness, cut intervals,
empty yields); statements are unchanged. The phase-three proof targets
the new statement as well.

## 09 phase 4 (2026-11-29)

Verification evidence:
- Run 46165268013 (phase-1 leaf fix): SUCCESS.
- Run 46165582005 (phase 2): SUCCESS, full library plus textual guard.
  Audit printed only subsets of propext, Classical.choice, Quot.sound
  for all 11 audited declarations, including typed_kernel_reduction_semigroup,
  grammar_kernel_capture, typed_kernel_to_weak, costNodeLanguage_eq_least,
  finite_reachable_loop_empty, kernel_lower_bound_of_cover. No sorryAx or
  additional axioms in those audited dependencies.
- Run 46166039533 (phase 3): FAILED at CostContext.costContext_local,
  where LocalContext was not unfolded in simpa. Fixed by explicit unfolding
  in c5fc2081085377ca427ea64be0909423f14c9d13. Downstream proof status pending.

New source, pending CI:
- Core.WordCuts: extract list cut comparison, suffix comparison and last-letter
  equality from derivation-specific code.
- Families.BracketedEnumeration: finite enumeration, tree-length bounds.
- Families.RightmostReplacement: exact rightmost marked suffix replacement,
  witness tree and prefix length; proves the concrete capture condition of
  lem:one-word without requiring general node-occurrence rigidity.
- Families.BracketedCFG: finite level-indexed mixed CFG, correspondence with
  indexed-tree language (designate E_h as initial instead of redundant S₀).
- Paper09.DeletionLowerBound: proposed complete specialization of
  thm:general-lower to M_n and its typed counterpart via kernel reduction.
  The final statements assume only the target-language equality, an SPP,
  uniform RHS/kernel bounds and (typed version) homogeneous kernels and
  rule-fibre consistency; no capture or covering hypothesis remains.
- Audit imports the new modules and prints axiom dependencies. CI now builds
  the 09 audit target first, then the full library.

These additions are proof SOURCE, not verified theorems until the new
build and dependency audit pass. The general node-occurrence lemma,
upper bounds for F_n and H_n, and total-length frame and kernel results
remain open formalization work. No manuscript changes; no merge.

## 09 phase 5 (2026-11-29)

CI runs 46167178399 and 46167401170: the corrected CostContext,
Core.WordCuts, DerivationCut, PrefixBlockBound and AncestorHistory all
compiled successfully. GeneralKernelLowerBound had precisely two reported
elaboration errors (minimum-cost witness and Nat strict/non-strict inequality).
BracketedEnumeration had one reported membership decomposition error.
Corrected all three without changing theorem statements, in
24bffe9c, c2b53fe, d3129ac. The main boundary_prefix_bound induction produced
no reported error in those runs; the module as a whole has not yet passed.
Run 46168092925 tests the corrected lower-bound sources.

Upper-bound foundation: Families.UnaryFrames contains explicit unary
wrapping/unwrapping, exact singleton-frame descriptions relative to L_n
and M_n, and frame length 2k. This targets the frame part of
prop:deletion-upper(a,b) and prop:untyped-frames. It is imported in
Paper09.Audit, with an axiom audit. Grammar H_n and F_n themselves, their
production counts, and the general node-occurrence lemma remain to prove.
No manuscript edits or merge. Latest inspected manuscript blob remains
a2c2bde0ef4f418680ee00ea026b89eab1f23fab.

## 09 phase 6 (2026-11-29)

Evidence: CI runs 46168092925 and 46168179493 both compiled
CFG.GeneralKernelLowerBound (including general_kernel_lower_bound)
and Families.BracketedEnumeration successfully. The complete audit
was blocked by two unnecessary omega calls in RightmostReplacement,
one list-cons normalization in BracketedCFG, and two simplification
issues in UnaryFrames. Corrected those in 6a59edef, 2a05d326, dfe14456;
the new run and final axiom audit still need confirmation.

New upper-bound sources (not yet build-confirmed):
- Families.MarkObservation: exact two-bracket mark observation with a
  fresh empty-word value (Option Bool); append law and exact fibers
  on fullLanguage, clean singleton and deletedLanguage.
- Families.MarkedCFG: H_n labels Fin n × Bool (false at height j,
  true at height j+1), exact rules as in prop:deletion-upper(b),
  least-closed yield correspondence, initial language M_n,
  cardinality 2n and RHS bound 4.
- Paper09.MarkedUpperBound: rule-fibre consistency and singleton
  frame description with frame length <= 2n for each category.
- Paper09.LowerBoundAudit: separate CI target for the general and
  concrete lower bounds and their axiom dependencies, before the
  broader upper-bound audit. This prevents unfinished upper-bound
  work from blocking the earlier verification step.

Remaining: verify new code, exact production count 6n-4 (requires a
finite rule enumeration without duplicates), package markObs as the
specific surjective finite-semigroup observer, general node-occurrence
replacement and strong kernel claims, F_n and total-length results.
No manuscript edits or merge. Current source blob remains a2c2bde0.

## 09 phase 7 (2026-11-29)

**VERIFIED lower bounds**: CI run 46221137468, independent LowerBoundAudit
step succeeded. Inspected the actual job log (141215873216). Axiom dependencies
of general_kernel_lower_bound, rightmost_capture, deleted_kernel_lower_bound,
deleted_typed_kernel_lower_bound are exactly [propext, Classical.choice,
Quot.sound]; levelRules_initial_language uses [propext, Quot.sound].
No sorryAx or project axiom in those declarations. This closes the lower-bound
side in the shared mixed-rule semantics, with uniform parameter bounds and
the typed rule-fibre bridge. The later upper-bound step failed at
MarkObservation.markObs_append; fixed the reported list normalization in
b90d727. The full current library is not yet green.

New proof sources, CI not yet confirmed:
- Families.MarkedRuleCount: explicit injective encoding of H_(k+1)
  productions by Fin(k+1) + Fin(k+1) + (Fin k × ExtraMarkRule),
  soundness and exhaustiveness of the enumeration, cardinality 6(k+1)-4.
- Families.MarkSemigroup: actual two-element semigroup U_1 and surjective
  finite-semigroup typing, with fresh identity and the map to the Boolean
  observation.
- Paper09.MarkedPresentation: transport of fibre consistency and strong
  singleton frames to the actual semigroup observer; one packaged theorem
  for the exact H_n rule set, language, size, and strong 1-FCP.
- Audit includes the above and prints their axiom dependencies.

Next: resolve upper-bound CI, prove the general node-occurrence replacement
lemma and strong singleton kernels, construct F_n, and strengthen the general
lower bound to a sum-of-distinct-production-lengths budget for Theorem C.
No manuscript edits or merge. Source snapshot a2c2bde0 remains the target.

## 09 phase 8 (2026-11-29)

CI run 46221648582: independent lower-bound audit succeeded again;
UnaryFrames, MarkObservation and MarkSemigroup compiled. MarkedCFG failed
only on the RHS-length decide tactic (free variables) and rewriting the
initial mark projection. Fixed these in bff1477; downstream rule-count
and frame-presentation build results remain pending.

New proof sources (not yet CI-verified):
- Families.TreeSlots: prefix rigidity across heights and arbitrary
  continuations; genuine one-hole tree contexts and plugging; extract a
  same-height slot from a substring occurrence inside a tree serialization.
  This proves the replacement consequence of lem:nodes; separate uniqueness
  of the complete indexed tree has not yet been audited.
- Families.SingletonKernels: singleton closures for L_n, and both clean
  and marked singleton closures relative to M_n. A clean binary embedding
  provides the context distinguishing the deleted clean word.
- Paper09.MarkedKernelUpperBound: homogeneous singleton kernels for H_n,
  typed closure = nonterminal yield, strong 1-FKP for the Bool observation,
  untyped SPP via kernel reduction and uniform kernel length upper bound.
  Transport to the exact semigroup interface and exact attainment of the
  max length are still separate obligations.
- Audit now includes occurrence extraction and the kernel upper bounds.

Remaining: stabilize CI, prove exact production enumeration and typed
frame presentation, transport strong kernels to markTyping, construct F_n,
and formalize total-length lower bound via the distinct-production budget.
No manuscript edits or merge. Manuscript blob a2c2bde0 unchanged.

## 09 phase 9 (2026-11-29)

Run 46222110402: lower-bound audit succeeded again; MarkedCFG and
MarkedUpperBound compiled, including initial-language equality, Bool
rule-fibre consistency and strong singleton-frame presentation.
MarkedRuleCount and TreeSlots had reported elaboration errors; fixed
them in 8ef7526 and 380c81f respectively. Their new build is pending.
No new axiom audit yet for the upper-bound statements.

New proof sources, not yet CI-confirmed:
- CFG.ProductionBudget: sum-of-distinct-RHS-lengths kernel bound, obtained
  by erasing the selected production from the available finite set along
  the minimum derivation spine. Handles empty suffix as well.
- Paper09.TotalKernelLength: exact production and exemplar length charges
  from def:presentation (including +1 per item); finite empty-kernel
  closure for nonempty alphabet; squared integer form of the general
  total-length lower bound, specialized to M_n, typed and untyped.
- CFG.RhsSplit: inverse concatenation law for arbitrary mixed RHS.
- Families.FirstMarkTemplates: first marked-node templates for F_n;
  RHS length bound, lower-level labels, soundness and completeness.
- Families.FrameCFG: finite F_n (Option (Fin n)), start language M_n,
  exact lower-level yields, n+1 labels, singleton frame property,
  RHS bound max(4,3n) (sharpen to 3n for n>=2; n=1 separate).
- Audit imports new modules and prints dependencies.

Remaining: verify all new modules; exact F_n production enumeration
and maximum RHS attainment; strong kernel typing transport and
maximum-length attainment; H_n total-length upper bound, frame total
lower bound for collapsed observers; remaining Theorem B and learners.
No manuscript edits/merge; target TeX blob a2c2bde0 unchanged.

Phase 9 follow-up: run 46222582923 compiled TreeSlots, SingletonKernels,
MarkedRuleCount and MarkedPresentation, including the exact 6n-4 rule
count and complete surjective-semigroup strong one-frame presentation.
MarkedKernelUpperBound failed on two singleton coercions and one false
Boolean conditional in the length inequality. Fixed those; recheck
pending. Full audit was blocked, so new declarations' axiom lists
are not yet independently inspected.

## 09 phase 10 (2026-11-29)

Run 46222942360: compiled CFG.ProductionBudget, Paper09.TotalKernelLength,
CFG.RhsSplit, Families.FirstMarkTemplates and Families.FrameCFG, along
with previous successful modules. Thus the exact squared total kernel
length lower bound (typed and untyped) and F_n language and singleton
frame equalities have compiled. Whole audit failed on the previously
reported MarkedKernelUpperBound errors, fixed after that run in 99e1053;
new verification pending. LowerBoundAudit remains successful.

New sources, pending CI:
- Families.TemplateCount: finite recursive template enumeration with
  disjoint left/right images and root singleton; exact 2^n-1 count and
  maximal length 3n attained.
- Families.FrameRuleCount: exact nonstart/start production enumeration
  and disjointness; 2^n+2n-2 rules, RHS bound 3n including n=1, attainment.
- Paper09.ExactPresentations: F_n combined presentation theorem;
  H_n strong singleton kernels transported to actual semigroup observer;
  maximum kernel length attained; explicit frame presentation cost
  5(6n-4)+2n(2n+1), including +1 charges as in def:presentation.
- Paper09.VerifiedCoreAudit: independent audit of 12 previously compiled
  results, including total length and H_n presentation. CI runs this
  before the complete audit so unfinished proofs do not block evidence.

Next: inspect core axiom audit and new build errors; complete Theorem A
packaging; Theorem B frame monotonicity/counterexamples; Theorem C frame
total lower bound under observer collapse and learner consequences.
No manuscript edit or merge. Target TeX blob a2c2bde0 unchanged.

## 09 phase 11 (2026-11-29)

VerifiedCoreAudit succeeded in runs 46223640260 and 46223661337.
Inspected job 141223746336: all 12 audited declarations have dependencies
[propext, Classical.choice, Quot.sound] or [propext, Quot.sound].
In particular exact markedGrammar_frame_presentation, general_kernel_production_budget,
general_kernel_total_length, deleted_kernel_total_length,
deleted_typed_kernel_total_length, fullLanguage_replace, the three singleton
closure identities, frameRules_initial_language and frameRules_singleton_frame
are audited. Independent lower-bound audit also succeeded. Full CI still
failed on two local elaboration issues (right-template cancellation and
Nat max simplification in kernel witness length). Corrected in aa7e3c6,
4cd59df and 23af0b1; recheck pending.

New source (not yet verified):
- CFG.ProductRefinement: exact product yields and SPP lifting using
  CostDerives; all pairs for the untyped version.
- CFG.AllowedRefinement: admissible subtype construction, exactly prunes
  incompatible coarse types; preserves all actual derivations and language.
- CFG.FinitePresentations: finite rule witnesses for subtype product and
  literal kernel extension; uses a finite cover followed by exact filtering.
- Paper09.ObservationDuality: grammar-level StrongFrame, VeryWeakFrame,
  WeakKernel, VeryWeakKernel; weak-to-vw and finite vw-to-weak construction,
  kernel coarsening and forgetting, frame category refinement, strong
  and very weak frame refinement on admissible products, rhsType factorization
  and rule typing coarsening. Unit observer is the untyped endpoint, NOT
  s_0 (which distinguishes epsilon). These are constructive grammar-level
  statements of the positive directions of prop:duality; language-class
  packaging, finite subtype instances and full semigroup-refinement
  interface remain to be integrated/audited. No claim on strictness or
  weak-FCP monotonicity. Audit imports these modules.

Next: prioritize new CI failures, exact presentations, positive duality
packaging, then strict witnesses and frame-total lower bound.
No manuscript edits or merge. Exact TeX blob a2c2bde0 checked again.

## 09 phase 12 (2026-11-29)

Run 46224261791 (job 141225648220): lower and verified-core audits
succeeded. Newly compiled:
- Paper09.MarkedKernelUpperBound (strong one-kernel, untyped SPP, length).
- Families.TemplateCount (exact 2^n-1, maximum start-template length).
- CFG.ProductRefinement, CFG.AllowedRefinement, CFG.FinitePresentations.
Full audit failed on FrameRuleCount (three local coercion/projection
issues) and ObservationDuality (coarse and fine observer universe
mismatch). Fixed these in 4efc63e and ace1a2d; new CI pending.

New source, not yet CI-verified:
- CFG.ObservationInterface: surjective multiplicative word observation,
  surjectivity of the fresh-identity semigroup evaluation; equivalence of
  semantic rule-fibre consistency and syntactic typing, refinement
  factor preserving identity/product derived from surjectivity.
- Paper09.DualityClasses: six strong/weak/very-weak grammar properties
  and finite grammar language classes, eight positive inclusions or
  equalities of prop:duality combined in observation_duality_classes.
  The language-class layer uses small types (Type 0), sufficient for
  the manuscript's finite alphabets and grammars; the common underlying
  theory remains universe polymorphic.
- CFG.FrameSeparation: reachable same-type replacement outside the
  target language must be rejected by some frame of its category.
- Paper09.MarkedNodeBound: exact single-mark word at height j+1 and
  context/yield bounds of lem:marked-node. Uses audited arbitrary
  substring replacement and compares lengths of restored clean words
  directly, avoiding a separate derivation interval model.
- Audit now imports both class duality and marked-node proof.

Remaining: verify new code; complete exact presentations and audit
the newly compiled modules; prove mixing and finite injection into
production/position/offset/suffix-length codes (frame-total);
strictness and weak-FCP counterexample, learner results. No manuscript
edits or merge. Target TeX blob a2c2bde0 remains unchanged.

## 09 phase 13 (2026-11-29)

Run 46224745899 (job 141227152752): newly compiled FrameRuleCount
(exact F_n production count and RHS maximum), ObservationDuality,
ObservationInterface, DualityClasses (positive language-class inclusions),
FrameSeparation and MarkedNodeBound. Only remaining reported error was
Nat multiplication commutativity in ExactPresentations, corrected in
9a0a1a5. Run 46226141588 at that commit has now passed the entire 09
Audit build step (including ExactPresentations, positive class duality
and marked-node bounds); full library/guard still running and detailed
axiom log not yet available at the time of this update.

New proof sources, not yet CI-confirmed:
- Families.CleanPaths: list-of-Bool clean paths, exact restoration,
  prefix length injectivity at fixed depth, markedPathWord, mixing lemma.
  Unlike the manuscript bracket matching argument, uses unique clean
  restoration plus lengths; verified TreeSlots replacement is reused.
- CFG.CrossingRule: cost-decreasing descent to a rule crossing a specified
  interval of length >=2, including nullable siblings and unary rules.
- Paper09.FrameCollision: actual crossing witnesses, same-cut lemma,
  splicing at equal production/position/mark offset/suffix length; clean
  restoration makes equal suffix lengths imply equal suffixes.
- Paper09.FrameTotalLowerBound: finite binary path enumeration and
  injection into dependent production-position codes times internal
  offset and suffix length. Exact inequality for n=j+1+d:
  2^d <= (sum RHS lengths)*(3*2^j-1)*(ell+1).
- Paper09.FrameTotalSquared: frame length charge, exact squared form
  2^(1+d) <= (productionLength P + frameLength C)^2 for collapse of
  height-one marks, including untyped endpoint. Uses uniform bound
  ell=frameLength C-1, rather than computing a maximum, and handles
  empty frames with a nonempty production set.
- Paper09.PresentationAudit: independent audit of exact presentations,
  positive duality and marked-node lemma before new lower bound checks.
  CI workflow updated accordingly.

Remaining: verify new modules and inspect final axiom lists; strict
witnesses of Theorem B and weak-FCP counterexample; remaining learner
results and supplementary examples. No manuscript edits or merge.
TeX blob a2c2bde0 rechecked.

## 09 phase 14 (2026-11-29)

Run 46226141588 at 9a0a1a5 is now confirmed FULL SUCCESS: lower and
core audits, complete then-current 09 audit, library build and textual
placeholder/project-axiom guard. This is a known-good baseline before
the new frame-total and strictness work, not the current branch head.

Run 46226587851 (job 141232911935): independent PresentationAudit
succeeded; all ten declarations have only [propext, Classical.choice,
Quot.sound] or a subset thereof; ruleFiberConsistent_iff_syntactic
has no axiom dependencies. Verified frameGrammar_presentation,
markedGrammar_total_upper, markedGrammar_semigroup_strong_one_kernel,
markedGrammar_kernel_length_attained, markedGrammar_untyped_kernel_spp,
observation_duality_classes, allowed_yield, allowedRules_finite and
marked_node_context_bound. CleanPaths (including path_mixing) and
CFG.CrossingRule compiled. Full audit failed at FrameCollision.lean:84
because rewriting V changed the dependent index of CrossingWitness.
Replaced the rewrite by a separate equality between terminal words
using congrArg on a triple (763c0c3). Run 46227025475 pending.

New sources, not yet CI-verified:
- Paper09.StrictKernelWitness: manuscript's exact alphabet a,b,y,z,
  P, Lplus, Lminus, LK; surjective indicatorTyping into the existing
  MarkValue two-element semigroup; integer a/b gap; diagonal exclusion;
  no_veryWeakKernel and LK_not_fine_veryWeak. Uses a uniform bound
  on the sum of lengths of all finite kernels, a word a^(bound+1),
  and the context (epsilon,b^(bound+1)), including empty kernels.
- Paper09.StrictKernelClosures: unique-marker cancellation reusable
  lemma; exact distributions of z and y, singleton_z_closure and
  singleton_y_closure. This covers the closure identities of the
  upper half of prop:strict-kernel; the exact S+/S- grammar and s0
  language-class membership remain to be packaged.
- Audit imports both modules and prints dependencies.

Remaining: finish frame-total CI, strict-kernel upper grammar,
strict-context (including pumping argument), weak-FCP counterexample
and learner consequences. No manuscript edits or merge. Target TeX
blob a2c2bde0 checked again.

## 09 phase 15 (2026-11-29)

Run 46227443222 (101) again passed all three independent earlier audits.
Full audit failed in FrameCollision (append equality elaboration) and
StrictKernelWitness (extra explicit word argument to the soundness
inclusion). Fixed these in 47b0d29 and ca8f7b7, respectively. Run
46228663104 (102) recheck pending at time of writing. No new verified
theorem claimed from a failed build. Last full green remains 9a0a1a5
(run 46226141588).

New proof sources, pending CI:
- CFG.TerminalWrapping: exact RHS semantics of a single nonterminal
  with literal terminal prefix/suffix, and literal/wrapped derivation
  constructors, reusable in other witness grammars.
- Paper09.StrictKernelGrammar: the exact eight productions of the
  manuscript, both start symbols initial. Soundness from arithmetic
  preservation of imbalance; completeness via excess a/b followed
  by paired wrapping. Exact Lplus/Lminus yields, union LK, surjective
  one-element semigroup s0, strong singleton kernels, coarse very
  weak membership, indicator refinement and strict inclusion for all
  k>=1. These rely on prior StrictKernelWitness/StrictKernelClosures.
- Paper09.FrameTotalAudit and CI separation: audit frame-total chain
  independently, then attempt the strict-kernel module even if
  the frame-total step fails. Full audit still required for success.

Next: recover actual CI logs and fix remaining errors before adding
more large proof modules. Strict context requires a general reachable
pumping decomposition for infinite languages; weak-FCP counterexample
requires the exact KY2017 grammar and Appendix context equalities;
learner results remain. No manuscript edit or merge. TeX blob
a2c2bde0 rechecked.

## 09 phase 16 (2026-11-29)

Run 46228929287 (108), job 141240139366: all three earlier independent
audits succeeded; FrameCollision and StrictKernelWitness compiled.
In particular markedPath_crossing_collision and LK_not_fine_veryWeak
are now compiled, though new axiom logs are not yet inspected.
The finite injection/counting theorem itself remains unverified.
FrameTotalLowerBound failed on the attached-finset sum, two dependent
rewrites, and three length goals where omega treated local let aliases
as distinct. StrictKernelClosures failed on the token n≤m (notation
ambiguity), preventing downstream checks of its two closure identities
and StrictKernelGrammar. Fixed the whitespace in f70f2cb and the
cardinality / equality / length proofs in de060f4. Run 46230820457
(109) is pending at time of writing.

New sources:
- CFG.ReachablePumping: large child extraction from CostDerives,
  positive productive local self-context from a repeated ancestor in
  a minimum-cost derivation (epsilon-only loops contradict minimality),
  reachable_pumping for words longer than (max rho 1)^|N|,
  and all pumped words with the original reaching context. No language
  finiteness assumption. This is new proof source pending CI, intended
  for prop:strict-context, not yet the strict-context witness itself.
- Paper09.WitnessCoreAudit: six independent axiom checks of the
  already compiled mixing/crossing and negative kernel witness.
  Workflow runs this before frame-total and positive kernel integration.
- Paper09.Audit imports and audits the new reachable pumping lemma.

Remaining: inspect run 109 and later CI; finish frame-total arithmetic
and strict-kernel closure/grammar integration; specialize reachable
pumping to the c/d witness of prop:strict-context; weak FCP
nonmonotonicity, ideal restriction and learner results.
No manuscript edits or merge. TeX blob a2c2bde0 rechecked.

## 09 phase 17 (2026-11-29)

Run 46231010080 (112), job 141246565863: all four independent
audits succeeded. WitnessCoreAudit inspected: path_mixing,
crossingRule_exists, CrossingWitness.mix, markedPath_crossing_collision,
no_veryWeakKernel and LK_not_fine_veryWeak have only the standard Lean
axiom dependencies (propext, Classical.choice, Quot.sound).
StrictKernelClosures compiled, including singleton_z_closure and
singleton_y_closure. No independent axiom audit of these two identities
yet. FrameTotalLowerBound had a single remaining word-definition
unfolding error. StrictKernelGrammar had three replicate simplification
errors. Fixed in b8c9e30 and 648f6eb; new CI pending.

New sources, not yet verified:
- Paper09.StrictContextGrammar: exact manuscript alphabet a,b,c,d,
  LC={a^m c b^(2m)}, LD={a^m d b^n | n<=m<=2n}, L=LC union LD;
  exact five-rule grammar, both initials, yields, surjective mark-c
  typing, strong and very weak singleton frame membership. Uses
  arithmetic completeness induction on n for the d branch.
- CFG.ClosedContextPumping: genuine local contexts preserve arbitrary
  GrammarClosed families; iteration pumps an enlarged SPP category.
- Paper09.StrictContextObstruction: replicate splitting, c-context
  shape, exact d-block membership, pump-word formula; finite-frame
  obstruction CONDITIONAL on a structured pump with outer a/b blocks,
  positive loop a^i / b^(2i), and bottom a^m c b^n. Uses finite maximum
  frame length and a^3k d b^2k to violate the target after pumping.
  Extraction of this structured pump from reachable_pumping remains
  to be formalized, as does final language-class nonmembership and
  strictness. No claim of completed negative strict-context proof.
- Independent CI step for strict-context witness added.

Next: inspect new runs, finish frame-total and kernel witness audit,
verify ReachablePumping and structured pump extraction, then ideal
restriction, weak-FCP nonmonotonicity and learner results. No manuscript
edits or merge. Target TeX blob a2c2bde0 rechecked.

## 09 phase 18 (2026-11-29)

Run 46231426958 (120), job 141247882164, succeeded on all independent
audits through FrameTotalAudit and on StrictKernelGrammar. Inspected all
seven FrameTotalAudit declarations: only propext, Classical.choice,
Quot.sound, no sorryAx or project axioms. In particular
frame_production_lower_bound, frame_total_length_squared and
untyped_frame_total_length_squared are now audited. Theorem C's main
upper/lower inequalities have all passed independent axiom audit.
StrictKernelGrammar (including kernel_strict) and StrictContextGrammar
(including L_fine_strong and L_fine_veryWeak) compiled; axiom audit of
these newly compiled statements still pending. Full CI failed only
at the last application of minimum_node_cost in ReachablePumping
(line 152); fixed by explicit NodeCost unfolding in c0a67d2.

New source, not yet CI verified:
- Paper09.StrictContextSeparation: split_marker, c_block_counts,
  no_d_in_L, replicate3_split, c_loop_shape. Pumping down leaves a
  c-word (no d); comparison of a/b counts enforces b-growth = 2*a-growth.
  If the central c is in the outer prefix/suffix, both loop pieces lie
  on the same homogeneous side and positive growth contradicts balance.
  Thus the bottom word contains c and the required structured pump is
  extracted. Uses previously compiled unique-marker cancellation.
  Integrates finite rule bound, reachable_pumping, conditional
  obstruction, trivial s0 and untyped observations, negative membership,
  and strong/very-weak strict language class inclusion for k>=1.
- Paper09.StrictKernelAudit: eight independent axiom checks of
  previously compiled kernel separation and positive context grammar.
  Workflow uses this before checking StrictContextSeparation.
- Audit imports the new separation and independent audit.

Next: verify repaired pumping and new context proof, inspect independent
kernel/positive context axiom logs. Remaining major work: weak-FCP
nonmonotonicity, ideal restriction and learner results. No manuscript
edits or merge. Target TeX blob a2c2bde0 rechecked.

## 09 phase 19 (2026-11-29)

Run 46232172371 (125), job 141250182033: independent StrictKernelAudit
succeeded. Inspected eight declarations: standard propext,
Classical.choice, Quot.sound or subsets only. In particular kernel_strict,
both singleton closures, LK_coarse_strong, and the positive strong/vw
context witnesses are now audited. CFG.ReachablePumping and
CFG.ClosedContextPumping compiled. The negative context obstruction
failed on successor multiplication and an ambiguous inequality token;
fixed in c2427d3. Recheck 46233689861 (126) pending at time of writing.

New proof source, pending CI:
- CFG.PrunedRefinement: admissibility required only for RHS nonterminals;
  derivation lifting and exact retained yields. Generalizes the earlier
  product refinement, permitting deletion of some initial fibres.
- CFG.IdealRestriction: TwoSidedIdeal, ForcesIdeal, idealLanguage,
  idealAllowed, exact restricted yields and language, frame/fibre
  invariance, SPP preservation, strong presentation preservation,
  finite typed rules, cardinality and RHS bounds. Uses the original
  context sets without changes. This implements prop:ideal in the
  common library; the final finite-context presentation wrapper and
  thm:general-gap packaging remain. Audit imports the module; independent
  CI step added.
- Re-read prop:weak-not-preserved and Appendix weak. It relies on
  Kanazawa--Yoshinaka 2017 Lemmas 8,12,13, including Ogden's lemma for
  the arbitrary-grammar negative part. No formalization of these
  external results yet; do not silently assume them as Lean axioms.
  Need exact grammar/context identities and negative Ogden argument.

Next: finish CI for context separation, ideal restriction, package
general gap; tackle weak-FCP appendix and learner statements. No
manuscript edits or merge. TeX blob a2c2bde0 rechecked.

## 09 phase 20 (2026-11-29)

Run 46233865262 (129), job 141255430153: all six earlier
independent audits succeeded. CFG.PrunedRefinement and
CFG.IdealRestriction compiled on first attempt (independent CI step).
StrictContextObstruction also compiled. StrictContextSeparation
reported only two definitional unfolding errors (apow/bpow versus
List.replicate at lines 82 and 104). Fixed in 598c8b4; run
46234786280 (131) is pending. No claim of full CI success yet.

New source, pending CI:
- Paper09.GeneralGap: ideal_eq_delete, finite frame presentation
  wrapper with the original context card/length and RHS/cardinality
  bounds; deletion_gap_kernel_bounds connects one_word_deletion_capture
  to general_kernel_lower_bound and general_kernel_total_length via
  typed_kernel_spp_iff. General_gap combines the upper witness and
  universal rival grammar lower bounds, with the squared integer form
  4*|R| <= Lambda^2; untyped rivals represented by the Unit observation.
  Requires Nonempty alpha as in the existing finite-empty-closure
  lemma (the paper's nonempty alphabet setting). This is the generic
  WordObservation version of thm:general-gap, not just the bracketed
  family. The ideal strong case remains separately established by
  ideal_frame_strong. Renamed reserved prefix token in 9066adb.
- Paper09.IdealGapAudit: nine independent axiom checks, including
  the prior compiled ideal-restriction core and new general gap.
  Audit imports it and workflow checks it independently of strict
  context separation.

Next: collect CI for strict context, general gap, and final full
library; weak-FCP appendix (KY2017 Lemmas 8/12/13, Ogden) and learner
consequences remain. No manuscript edits or merge. TeX blob
a2c2bde0 rechecked for thm:general-gap.

## 09 phase 21 (2026-11-29)

Confirmed complete green CI at 9066adb (run 46234938784, #135)
and efe2468 (run 46234973362, #136): all independent audits,
full 09 audit, full library build, placeholder/project-axiom guard.
Inspected the logs of job 141258768550: general_gap,
frame_strict_strong, frame_strict_veryWeak, reachable_pumping,
and the nine IdealGapAudit declarations have only the standard
Lean axioms or subsets. The entire A/C major-result chain, B
positive inclusions and both strictness witnesses, and generic
ideal restriction/general gap are now verified. This is a new
known-good baseline, not yet the newly extended branch.

New sources (pending CI):
- Learning.SampleFactors: executable enumeration of nonempty
  prefixes/factors and finite sample union, exact membership,
  word length charges and 2*|nonemptyFactors(D)| <= ||D||^2.
  Includes epsilon-augmented factor set for the primal bound.
- Learning.Reconstruction: start-eliminated Rec_s rules (B/U/L),
  observed sample factors as nonterminals, sample-word initials,
  singleton-distribution equality, grammar-closed singleton
  closures from observation substitutability and D subset L,
  kernel SPP if the reconstructed language is L, cubic data
  bound for M_n. This is the current semigroup-compatible
  relational model, not a claim about the old executable or
  a separate proof of start-symbol elimination.
- Learning.PrimalDataBound: cardinality of nonempty kernels of
  size <= k by padded tuples; homogeneous kernels determine
  type so no extra type multiplier; integer data inequality
  3*2^n-n-5 <= (2*r+1)*||D||^(2*k+2) for a grammar satisfying
  the explicit candidate shape/limit SPP hypotheses. The
  operational KY2017 learner and its convergence/soundness
  are NOT yet formalized; RHS bound is an explicit hypothesis.
- Paper09.LearningAudit: seven independent checks; included in
  full audit and separate workflow step.

Remaining: CI of new learning modules, link Rec_s to full
start-symbol grammar, typed dual/primal stable-stage soundness
and dual refutation, weak-FCP nonmonotonicity (external KY2017
results/Ogden), supplementary examples. No manuscript edits or
merge. Target TeX blob a2c2bde0 checked for lem:rec-kernel,
cor:rec-data, cor:primal-data, prop:dual-refutation and prop:learners.

## 09 phase 22 (2026-11-29)

Run 46236213932 (#142), job 141262711476, passed all previous
independent audits, then failed at SampleFactors.lean:129. All
earlier lemmas in that file elaborated; the quadratic sample
cardinality proof had a mismatch between unfolded goal and folded
hypotheses in arithmetic. Fixed via explicit change in 9a3762f.
Run 46239266762 (#143) is in progress. Downstream reconstruction
and primal bound have not yet been compiled. Last known full green:
efe2468 / run 46234973362.

New proof sources, pending CI:
- Learning.StableSoundness: FactorsOf and ContextsOf; nonempty
  frame/kernel implies semantic values in the exhaustible test
  domain; rhs_realizes_eventually for simultaneous finite RHS
  choices; stable_reset_coverage; spp_of_target_tests; stable
  dual/primal soundness for fixed output grammar with exhaustive
  monotone tests and target coverage. Primal proof recovers both
  untyped and typed SPP via the audited reduction. These are
  semantic stable-stage theorems with explicit test and reset
  hypotheses, not an executable learner or proof that the
  algorithm's reset implementation meets those hypotheses.
- Learning.DualRefutation: exact binary-word deleted membership
  criterion, local invalid candidate witnesses (untyped and
  mark-typed), rejection forces cleanWord n into E, finite sample
  factor membership gives an actual datum of length >= 3*2^n-2.
  Here n denotes child height (paper n-1). Exact candidate
  availability at last reset and root frame identities for all
  three cases remain; this is not yet full prop:dual-refutation.
- LearningAudit extended with eight checks. No manuscript edits
  or merge. TeX blob a2c2bde0 checked for prop:learners and
  learner definition; prior dual-refutation extract remains current.

Next: fix CI for all Learning modules; bridge to actual reset
candidate sets and full start-symbol reconstruction; weak-FCP
nonmonotonicity and external KY2017/Ogden results remain.

## 09 phase 23 (2026-11-29)

Run 46239458993 (#146), job 141272737596, passed all earlier
independent audits. Learning.SampleFactors compiled, including exact
nonempty factor enumeration and the quadratic bound. Learning
integration failed in three modules: StableSoundness (ambiguous
subset proof and unsupported non-subset notation), PrimalDataBound
(dependent rewrite of Fintype.card in Fin index), Reconstruction
(closed decide with free variables, trailing empty append in two
cases). Fixed in 93660db, 7acf06d, 9a8e63e respectively. Run
46239958337 (#149) pending; no claim these fixes have passed CI.

New sources, pending CI:
- CFG.FreshStart: generic fresh initial label Option N, old
  productions lifted with some, unit productions from none to
  initial labels, optional epsilon production. Exact lifting of
  RHS realization, preserved old yields, exact new start language,
  and equality to original multi-initial grammar without epsilon rule.
- Learning.FullReconstruction: actual B/U/L/S relational
  reconstruction with the fresh start symbol, optional epsilon
  production iff sample contains epsilon. Start-elimination bridge,
  kernel SPP from full reconstruction equality, fullRec_data_lower_bound
  and rec_characteristic_lower_bound. RecCharacteristic requires
  the sample and every finite extension inside the target to
  reconstruct the target. This is the manuscript's positive-data
  reconstruction model; no executable implementation claimed.
- LearningAudit extended with five checks for the above.
- Exact source blob a2c2bde0 re-opened at lines 938--974
  (lem:rec-kernel). No manuscript edits or merge.

Next: collect latest learning CI errors and finish all proof repairs.
Remaining algorithmic obligations: last-reset candidate availability,
concrete stable test and reset construction, full dual/primal
convergence connection; weak-FCP appendix (KY2017/Ogden), supplementary
examples. Last fully green snapshot remains efe2468 / run 46234973362.

## 09 phase 24 (2026-11-29)

Run 46239958337 (#149), job 141274274512: all earlier independent
audits succeeded. SampleFactors, StableSoundness, PrimalDataBound,
and Reconstruction compiled, including the rec and primal data
bounds and stable semantic soundness. Only DualRefutation failed:
Tree.prefix_rigid was not in its imports. Added explicit TreeSlots
import in 018972d; recheck 46240433458 (#154) pending.
Run 46240079299 (#152), job 141274664108: additionally
CFG.FreshStart and Learning.FullReconstruction compiled. Thus
the full reconstruction and characteristic sample lower bound have
compiled, but the new learning axiom logs are not yet available.
This run predated the import fix, so still failed at DualRefutation.
Last full green remains efe2468 / run 46234973362.

Independent LearningCoreAudit created (475f658), workflow step
(a19690b), extended to all 16 compiled learning/fresh-start
declarations (f033c48). This ensures their axiom logs can be
obtained independently of subsequent dual proof failures.

Targeted new proof sources, pending CI:
- Families.TreeMirror: reverse serialization with exchanged
  brackets, mirror tree, involution and suffix rigidity derived
  from previously verified prefix rigidity.
- Learning.DualRootContexts: exact left and right binary-root
  quotients with a marked sibling; root_context_of_datum and
  root_context_of_sample establish existence of a context in
  Con(D_t) whose quotient in M_(n+1) is L_n. Together with the
  unary root lemma this implements the three root context cases
  of prop:dual-refutation. Imported into LearningAudit, four
  axiom checks. Still need actual last-reset candidate availability
  (including terminal tuple in H_t), and connection from stable
  learner rule tests to local rejection.
- Reopened main.tex blob a2c2bde0, prop:dual-refutation in full.
  No manuscript edits or merge. No claim of full learning
  algorithm verification, nor Algorithm 3 extension.

Next: inspect run 154 and new independent learning audit, repair
any new CI failures. Then finish dual candidate availability and
reset/test interface, weak-FCP appendix (KY2017/Ogden).

## 09 phase 25 (2026-11-29)

Run 46240659508 (#159), job 141276476812: all earlier independent
audits succeeded; LearningCoreAudit succeeded on all 16 declarations.
Inspected logs including final wrapped line: only standard propext,
Classical.choice, Quot.sound or subsets, no sorryAx or project axioms.
This audits the characteristic sample bound, full reconstruction,
conditional primal data bound, and conditional stable soundness.
TreeMirror and DualRefutation compiled, including suffix rigidity
and local rejection implies exponential datum length. DualRootContexts
reported only one singleton membership/equality mismatch in its last
binary case (line 109); fixed in 1fea5df. New CI pending. Run #154
passed LearningAudit and full 09 audit; at last check full library
step had not yet finished.

New sources, not yet CI verified:
- Learning.DualCandidates: ordered tuple occurrence (arbitrary gaps),
  mixed RHS assembly from terminal blocks, rule terminal provenance,
  actual unpruned dual label/candidate/rule/initial predicates with
  size k, rank r, syntactic typing and exact finite-test selection.
  DualLabel is the ambient label type, with allowed labels enforced
  by candidate/initial predicates (not yet a finite subtype).
  Semantic closedness makes any invalid candidate fail the finite test.
- Learning.DualStageBound: tree binary bracket pair provenance,
  root-context and terminal-tuple availability from a nonempty reset
  sample and equality of the stage grammar language to M_(n+1);
  singleton label availability and binary realization; typed and
  untyped stage-local exponential data bound with the actual
  candidate generator. Assumes semantic closedness at the stage,
  to be discharged from stable output and exhaustive tests, and
  nonempty reset sample. Uses child height n (paper n-1).
  Not an executable learner or completed convergence proof.
- Paper09.DualLocalAudit and separate CI step isolate five local
  refutation axioms. LearningAudit extends to stage-bound results.

Next: check CI and repair new module errors; connect concrete
stage predicates to stability/reset completeness and exhaustive tests.
Weak-FCP appendix and KY2017/Ogden external lemmas remain;
Algorithm 3 extension remains unverified. Reopened exact manuscript
blob a2c2bde0 for prop:dual-refutation lines 1033--1071.
No manuscript edits or merge.

## 09 phase 26 (2026-11-29)

Confirmed fully green run 46240433458 (#154), job 141275793255,
commit 018972d9b27b9a5a91de5b15451502c914452b5d:
all independent audits, full 09 audit, full library build, textual
placeholder/project-axiom guard. LearningAudit logs for the local
dual rejection statements use only standard Lean axioms or subsets.
This is the new known-good baseline, superseding phase 20's baseline.
It predates DualRootContexts, DualCandidates and DualStageBound;
those modules are not covered by the green run. Run #165 remained
in progress at the last check.

New source, pending CI:
- Learning.DualStableStage (54c4206): simultaneous eventual RHS
  realization with coverage required only for labels occurring on
  the RHS, rather than for all ambient labels. Literal RHS type
  and realization lemmas; reset_dual_covers proves the actual
  finite-test candidate generator accepts every reset datum via
  the singleton empty-context label and rank-zero literal rule.
  Finite sample-factor monotonicity/exhaustion; dual_stage_stable_sound
  proves language equality and SPP from positive presentation,
  stable rules and initials, and the explicit reset update condition.
  Uses the ambient DualLabel type with admissibility checked on
  rules/initials, so empty unused labels do not obstruct coverage.
  No proof of convergence, nor executable state machine claimed.
- LearningAudit imports this module and audits five new statements
  (c227346). Reopened exact manuscript blob a2c2bde0, lines
  607--640, prop:learners and its reset argument.

Next: inspect #165 and subsequent CI, repair new candidate/stability
modules, then compose stable-stage soundness with typed/untyped
dual_stage_bound and address finite label subtype. Primal concrete
candidate/reset connection, weak-FCP appendix (KY2017/Ogden), and
Algorithm 3 extension remain. No manuscript edits or merge.

## 09 phase 27 (2026-11-29)

Run 46241229066 (#165) passed all independent audits, LearningAudit
and full 09 audit. At the earlier check the final library/guard steps
were still in progress. Run 46241543451 (#168), job 141279244948,
confirmed DualStageBound compiled, including both typed/untyped
stage-local data bounds. Only DualStableStage failed: missing
leastClosed_closed import and two casts across local aliases
R and I. Fixed in a27e65a (explicit LeastSemantics import and
rewrites through local alias equalities). New CI required.
Independent DualStageAudit (5541456, workflow 75ac797) audits
seven compiled stage-local results, separately from the new
stability and recurrence modules.

New source (pending CI):
- Learning.DualConvergence (4989aeb): noncomputable recursive
  reset sample, retaining the previous reset iff new data are
  included in the previous grammar language; initial reset D 0.
  Stage predicates use current test factors and retained reset
  sample. Proves reset-on-failure, reset sample inclusion, and
  stable soundness by the previously authored DualStableStage.
  Derives reset nonemptiness for M_(n+1) from observed binary
  tuple provenance rather than assuming it. Typed/untyped
  dual_convergence_bound remove semantic closedness and exact
  language equality as explicit assumptions, assuming stabilization
  of rule and initial predicates and monotone exhaustive positive
  data. This is a relational/noncomputable model, not executable
  membership-query code. Ambient label representation and equality
  of rule/initial predicates rather than whole finite grammar
  records are intentional; finite subtype bridge remains.
  Stage zero is normalized to an initial reset; epsilon is always
  in the factor test set, agreeing with Sub(D) for nonempty D.
  No eventual convergence claimed. Child height n = paper n-1.
- LearningAudit imports DualConvergence and adds six checks
  (861239f).
- Reopened exact TeX blob a2c2bde0, learner definitions lines
  390--485 and prop:dual-refutation 1033--1071. No manuscript
  edits or merge.

Next: recover CI, finish existing proof errors and axiom logs.
Then finite candidate bridge, concrete primal candidate/reset
model, and weak-FCP appendix (KY2017/Ogden). Algorithm 3 extension
still unverified.

## 09 phase 28 (2026-11-29)

Confirmed fully green run 46241229066 (#165), job 141278253503:
all independent audits, full 09 audit, library build and placeholder
guard. Inspected LearningAudit logs for root_context_of_sample and
both dual_stage_bound statements: only propext, Classical.choice,
Quot.sound or subsets. This is the new known-good baseline at
1fea5df521d63e94c12d37e7d6bf3b83b19d2072. It does NOT contain
DualStableStage or DualConvergence. Run #172 was still running;
no new error log available at last check.

Main TeX changed from blob a2c2bde0 to
468b3fecfcbf02a1532542fc3999528f9a6bedec. Compared the entire
two files: only change is expanded strict-context pumping proof
(old lines 1177--1180 replaced by new lines 1177--1189). It matches
the already audited reachable_pumping and c_loop_shape arguments.
No learning theorem or definition changed. No manuscript edits by us.

New proof sources, pending CI:
- Learning.PrimalCandidates (09e0a22): finite subtype PrimalNT of
  nonempty homogeneous kernels (subset of factors of reset sample,
  card <= k), Fintype via injection into powerset, exact primal
  candidate predicate with ordered terminal tuple, syntactic typing
  and untyped context test, initial labels iff kernels subset L.
  Proves tuple occurrence total terminal length bound, giving
  rhs.length <= sampleSize(reset data) + r (stronger than the
  manuscript's coarse (r+1)*sampleSize+r), reset_primal_covers
  via singleton literal kernel rule, and fixed-reset stable
  soundness under exhaustive tests and explicit target coverage.
- Learning.PrimalStageBound (a9b1820): sampleSize monotonicity
  and primal_candidate_stage_bound using actual finite labels and
  actual RHS budget, with reset sample included in current sample.
  Still assumes language equality and typed SPP at this stage.
- Paper09.PrimalCandidateAudit (2452be9), integrated in full audit
  (4d6ab7a), independently checked by workflow (6452d93).

Remaining: CI for dual recurrence and finite primal modules; full
primal reset recurrence/equivalence across changing finite label
types, dual finite subtype and finite rule presentations, weak-FCP
nonmonotonicity (KY2017/Ogden), Algorithm 3 extension. No claim of
executable learners or eventual convergence. No main branch changes
or merge.

## 09 phase 29 (2026-11-29)

Run 46242148114 (#172), job 141281137050, and run 46242584693
(#177), job 141282507609, passed all earlier independent audits.
All seven DualStageAudit declarations use only standard Lean
axioms or subsets. DualStableStage compiled (including concrete
reset coverage and stable-stage soundness). DualConvergence failed
only on the universe of M in dual_run_reset_nonempty; fixed by
restricting this family-specific helper to Type in 8dbf335.
PrimalCandidates reported two errors: cast across primalKernel
alias and elaboration of the stable_primal_sound application.
Fixed in 6c4b974 with explicit membership and family arguments.
Run #179 (46244117304) pending. The prior full green baseline
remains run #165; no claim of green for the latest branch.

New source, pending CI:
- Learning.PrimalConvergence (5baa0a9, 4bd6f99): recursive reset
  with retained finite candidate sample and current context tests,
  failure/success equations and sample inclusion, monotone/exhaustive
  context tests, literal-rule coverage on reset. Language stability
  implies no subsequent reset (a reset would include a previously
  missing datum), permitting comparison on one fixed finite label
  type. PrimalStabilizes uses language stability and rule equality
  whenever reset samples agree, avoiding a cast between dependent
  label types. A bridge from equality of full grammar records to this
  predicate is not yet formalized. primal_run_sound then derives
  both typed and untyped SPP and exact language equality.
  primal_convergence_bound uses these plus terminal provenance
  to derive sample size >=2 and applies primal_candidate_stage_bound.
  No extra assumed SPP, target equality, RHS budget, or nonempty
  sample in the stated convergence bound. No claim of eventual
  convergence or executable implementation.
- PrimalCandidateAudit now checks five additional recurrence/soundness
  declarations (edfdf3a). Run #181 (46244296077) pending.
- Reopened current main.tex blob 468b3fecfcbf02a1532542fc3999528f9a6bedec,
  learner definitions (459--483). No manuscript edits or merge.

Next: prioritize CI repair and independent audit of the full dual
and primal run theorems. Then finite dual labels and finite rule
presentation bridge, weak-FCP nonmonotonicity/KY2017/Ogden,
Algorithm 3 extension, and final manuscript review package.

## 09 phase 30 (2026-11-29)

Run 46244117304 (#179), job 141287273767, passed all independent
audits including LearningAudit (full DualConvergence) and
PrimalCandidateAudit (finite PrimalCandidates and PrimalStageBound),
as well as the integrated 09 audit. At last check full library build
was in progress, so the individual axiom logs and textual guard are
not yet confirmed. Run #181 (46244296077), containing PrimalConvergence,
was still running. The latest completely green confirmed baseline
remains #165 until #179 completes.

New source, pending CI:
- CFG.SupportRestriction (88d245b): restrict an arbitrary ambient
  label type to a subtype containing all rule heads and initial
  labels. Exact successful cost-derivation lifting, RHS realization
  equivalence, preserved yields/language and SPP. No observer
  assumptions; applicable beyond learning.
- CFG.BoundedLists (df3ec04): finite enumeration of lists of length
  at most a natural bound over a finite alphabet, exact membership;
  finiteRulePresentation_of_rhs_bound for finite alphabets and NTs.
- Learning.FiniteDual (4e238d4): finite support of dual candidate
  labels. Contexts of reset data lie in a bounded finite cover;
  allowed frame sets embed into its powerset, with finite observer
  type. DualNT is the admissible subtype, finite by injection.
  finiteDual_yield/language/spp connect the existing ambient
  learner model to this finite NT type. Exact finite production
  presentation and syntactic typing transfer remain to be connected.
- Paper09.FiniteDualAudit (d4954e6), integrated (02fd91b) and
  independent CI step (47bc770). Nine checks.
- Reopened current manuscript blob 468b3fecfcbf02a1532542fc3999528f9a6bedec,
  prop:learners at lines 607--640. No manuscript edits or merge.

Next: recover #179/#181 logs and fix any PrimalConvergence errors;
connect finite rule presentation and typing to finiteDual; complete
weak-FCP appendix (KY2017/Ogden) and remaining Algorithm 3 extension.
No executable learner or unconditional eventual convergence claimed.

## 09 phase 31 (2026-11-29)

Run #179 (46244117304, job 141287273767) and #181 (46244296077,
job 141287830302) both fully green, including full library build
and textual placeholder/project-axiom guard. Run #181 is the new
known-good baseline at edfdf3abb1a6d0025e132f9306d96b63abfa2b6b.
Inspected logs for dual_run_sound, both dual_convergence_bound,
primalNT_card, primalStage_rhs_length, primal_run_sound, and
primal_convergence_bound: only standard Lean axioms. Thus
the recurrence-based conditional learning theorems, including
the improved RHS budget, are now checked. No unconditional
convergence or executable learner is asserted.

Run #186 (46244720497, job 141289148784) passed all preceding
audits, including primal convergence, but FiniteDual failed on
a single inferred projection in its Fintype injection (line 40).
SupportRestriction and BoundedLists compiled. Fixed explicit
domain annotation in c49ff83; recheck pending.

New proof sources pending CI:
- Learning.FiniteCandidatePresentations (006ced5): RHS typing
  commutes with support erasure; actual dual stage RHS bound
  sampleSize D+r; finite dual RHS length and typed semantics;
  exact finite production presentations for both learners via
  generic boundedLists. Assumes finite terminal alphabet and,
  for dual, finite observation type, as in the manuscript.
- Learning.PrimalSharpBound (34c1e95): strengthened stage and
  stabilization bounds, same hypotheses as checked originals,
  replacing (2r+1)d^(2k+2) by (d+r)d^(2k+1), using the verified
  ordered-tuple RHS bound and the existing cardinality and
  typed kernel lower bounds. This is a proposed improvement,
  not yet verified and not a manuscript change.
- Independent audit extensions b6b7dc1 and 5ed6631.
- No manuscript edits or merge.

Next: inspect the new CI results, repair any remaining finite
presentation and sharper bound errors, bridge finite grammar
stability to the ambient dual predicates; then prioritize the
weak-FCP nonmonotonicity appendix (KY2017/Ogden) and Algorithm 3
extension. Keep the original verified lower bound alongside the
strengthening until the latter is independently checked.

## 09 phase 32 (2026-11-29)

Runs #188 (46249402822, job 141303933836) and #191
(46249528804, job 141304334531) passed the independent finite
primal and finite dual audits, including the sharp primal bound
and the finite candidate presentations in #191. Full library
builds were still running at the latest check; final axiom
logs and textual guards remain to be checked. #181 remains
the last confirmed fully green baseline.

Reopened current Paper 09 main.tex blob
468b3fecfcbf02a1532542fc3999528f9a6bedec, appendix
app:weak (lines 1634--1770), in particular the use of
KY2017 Lemma 13 and Ogden's lemma in the negative direction.
No manuscript edits or merge.

New general CFG library proof code, pending CI:
- CFG.WeightedDerivation (4e42fb6): additive natural letter
  weight, weight <= length for weights <= 1, genuine weighted
  large-child extraction, bounded marked region. No CNF or
  epsilon-free assumption.
- CFG.WeightedHistory (77b71ef): retain only ancestors whose
  selected descent discards at least one mark; preserve positive
  marked growth under arbitrary subsequent descent.
- CFG.WeightedOgden (01142d4): cost-decreasing induction handles
  zero-mark chains without consuming the label budget; positive
  mark-loss steps consume the budget. For a word with weight
  > max(rho,1)^|N| obtain a reachable repeated category, positive
  loop weight, and marked region weight <= max(rho,1)^(|N|+1).
  WeightedPump.pumped supplies every pumped yield using
  the existing local-context theorem. This is a letter-weighted
  version, not yet arbitrary marking of positions; tagging and
  projection must be added if the KY proof needs that generality.
- Paper09.WeightedOgdenAudit (d011901), integration (c9748f0),
  independent CI step (92b347a): ten axiom checks.

Next: verify new weighted proofs in CI, inspect the exact KY2017
Lemma 13 proof and implement its language-specific obstruction,
then the positive weak-FCP grammar/closure identities. Do not
claim the appendix or full Ogden theorem proved merely from the
letter-weighted code. The Algorithm 3 extension is still open.

## 09 phase 33 (2026-11-29)

Run #191 (46249528804, job 141304334531) fully green,
including integrated 09 audit, full library build and textual
guard. New known-good baseline includes finite dual/primal
presentations and sharper primal data bound. Verified logs for
finiteDual_yield/language/spp, finiteDual_typed, finiteDual_presentation,
primalStage_presentation, and both sharp bounds: standard axioms
only (propext, Classical.choice, Quot.sound or subsets).
Run #197 (46250229765, job 141306555119) failed on the unresolved
existential cost witness in WeightedDerivation line 121.
Explicit composed cost supplied in 4c0d39c. WeightedHistory
and WeightedOgden not yet compiled in that run.

Reopened KY2017 primary text in Project reader 04, pp.117--128
(author manuscript pp.1--12), especially Lemma 7 and footnote 3
(pp.8--9) and Lemma 13 (p.11). The proof marks three distinct
blocks of a^p b^p # a^p $ a^p b^p a^p in succession. Merely
weighting a or b uniformly is not sufficient to reproduce the
chosen nested decomposition. Need prove nested loop extraction,
shape constraints from mirror language and subsequent exclusion
of large c^i d^i e^i blocks. The finite-frame argument is separate.

New proof sources pending CI:
- CFG.PositionOgden (febd28a): terminal alphabet alpha x Bool;
  taggedRules erase tags on RHS, same NTs and RHS budget.
  Lift and erase cost-indexed derivations, exact yield/language
  equivalence, erase reaching contexts. position_ogden gives
  arbitrary Boolean-marked positions, positive marks on pumped
  pieces, bounded marks in whole pump region, genuine projected
  repeated category and all pumped yields. This supplies the
  standard marked-word form, conditional on successful CI;
  the specific triple nesting required by KY is not yet proved.
- Distribution.FiniteFrameObstruction (652bce3): if every
  individual frame accepts a tail of z_n, every finite frame
  family accepts some common tail. If full closure eventually
  excludes z_n and its observer type matches, no finite typed
  frame characterization exists. Generic closure extension
  agreement when old words agree and both frame sets are
  restricted to old contexts. Hypotheses must still be proved
  for the concrete KY witness.
- Paper09.PositionOgdenAudit (54b290e), integration (b96cbd8),
  separate CI step (1576361): eight axiom checks.
- No manuscript edits or merge.

Next: check weighted and position CI errors, establish the
nested KY loops and language-specific frame obstruction, then
positive grammar/closure identities and typed refinement.
Algorithm 3 extension remains unverified.

## 09 phase 34 (2026-11-29)

Run #203 (46250939795, job 141308796076) still in progress
at the latest check, no new verified weighted/position results.
Last fully green baseline remains #191. Reopened current 09
appendix negative direction (main.tex lines 1720--1780) and
KY2017 Lemma 7/13 in Project reader 04 pp.117--128, including
footnote 3. The two independent pumping loops around D and
the restriction to nonabsorbing labels are separate obligations.

New sources, pending CI:
- CFG.AbsorbingRestriction (290a870): exact restriction to
  downward-closed nonterminal predicates; successful derivation
  lifting with support only on the RHS, preserved old yields,
  exact initial-language restriction. Absorbing-child theorem
  for two-sided absorbing element, syntactic rule typing implies
  downward closure of nonabsorbing labels; absorbing_language
  identifies restricted language with the nonabsorbing fiber
  complement. This supplies the generic deletion step in
  appendix (b); still need the concrete observer and KY language.
- CFG.NestedPumping (9bdfebb): iterate a local self-context
  independently of the plugged category, two independent
  loops around an inner label (both reachable context and
  generated word), local form of position Ogden, markBlock
  with exact erasure and weight, block_ogden_local. Fresh
  derivations of an inner yield may be used because extracted
  outer contexts are genuine substitution contexts. The KY
  specific loop shapes, existence of enough marks for each
  successive extraction, and all language constraints remain
  unproved; no claim of Lemma 7 or 13 completion.
- Paper09.NestedPumpingAudit (9625512), integration (1c3d1ce),
  CI (8e928e4): twelve new checks; independent build of absorbing
  restriction even if position/weighted dependencies fail.
- No manuscript edits or merge.

Next: recover actual CI errors before more dependent modules;
formalize KY concrete alphabet/languages and block-shape
constraints. Complete Lemma 13 negative obstruction, positive
weak-FCP grammar and closure identities, and final review package.
Algorithm 3 extension still unverified.

## 09 phase 35 (2026-11-29)

Run #203 (46250939795, job 141308796076): earlier independent
audits all passed; Distribution.FiniteFrameObstruction compiled.
WeightedDerivation failed only on the unsimplified empty-list
sides of the composed cost context. Fixed using explicit
List.nil_append/List.append_nil in a131a59. Run #208
(46251417324) still in progress at last check; no new Ogden,
position-tagging or absorbing-restriction success confirmed.
Last fully green baseline remains #191.

Reopened exact manuscript main.tex blob
468b3fecfcbf02a1532542fc3999528f9a6bedec, prop:weak-not-preserved
and appendix app:weak (including negative direction).
New sources, pending CI:
- Families.WeakFCPWitness (8b6719b): exact enlarged alphabet
  and L1, L2, L3, L4, L5, L1at, J0, L123, Lprime, Lplus.
  V0 and V use letter membership; HashTail uses a finite
  list of hash-prefixed V0 blocks, i.e. (#V0)*. V_decompose,
  J0_subset_L23 and V_subset_L23; plain-language lemmas and
  agreement of Lplus and Lprime on words without at-sign.
- Families.WeakFCPTransfer (899f92c): dollar-containing yield
  forces old contexts, exact closure agreement for a plain
  category with a dollar-containing yield; indicator on
  Option Bool with fresh identity, absorbing true, restricted
  grammar language equals Lprime. diagonal words c^n d^n e^n
  have plain nonempty type for n>0. Conditional
  dollar_obstruction_transfer connects KY2017 eventual
  acceptance/exclusion to failure of every finite typed
  frame characterization. The concrete KY2017 Lemma 13
  premises remain unproved; this is not a proof of the
  negative proposition itself.
- Paper09.WeakFCPTransferAudit (600bda2), integration
  (34189a1), independent CI step (b83bff5): seven checks.

Next: recover new CI logs and fix errors before building
the KY-specific nested loop and diagonal exclusion proof.
Positive grammar/closure identities and coarse refinement
remain. No manuscript edits or merge. Algorithm 3 extension
still unverified.

## 09 phase 36 (2026-11-29)

Run #208 (46251417324, job 141310259069): independent
AbsorbingRestriction build succeeded, FiniteFrameObstruction
compiled. WeightedDerivation still failed at the old
unsimplified empty-list context witness (the run predates
a131a59). Run #213 (46251989293, job 141312057521) still
in progress at latest check; no new weighted/position/nested
or concrete language verification confirmed. Full green
baseline remains #191.

Read KY2017 Lemma 7 and footnote 3, and Lemma 13 directly
from Project reader 04, author manuscript pp.8--11.
The proof needs a category with a dollar yield, category
shape V ($ or c^i d^i e^i) V0, frame shape
V x V0(epsilon or c^k % f^l), and bounded diagonal index
for actual yields. The first two independent loops enforce
the category shape; the diagonal bound uses context-free
pumping. All of those witness-existence obligations remain.

New sources, pending CI:
- Families.WeakFCPDiagonal (9b18317, 358666d):
  old-frame eventual diagonal acceptance, percent-tail
  acceptance for distinct indices, count-based rejection
  of c^n d^n e^n c^n % from L5 and Lprime, bounded-category
  percent frame, and eventual exclusion from full closure.
  category_eventual_diagonal_obstruction explicitly assumes
  CategoryShape, OldFrameShape, and bounded actual diagonal
  yields; it supplies the two tail conditions of the
  previously authored dollar_obstruction_transfer.
- Families.WeakFCPNegativeReduction (c8b496f):
  named proposition KYCategoryWitness packages the remaining
  existence theorem for every finite CFG for Lprime.
  restricted_finite supplies finite production presentation
  after deleting absorbing labels. weakFCP_not_typed_of_KY
  derives the exact negative language-class assertion for
  arbitrary k, conditional on KYCategoryWitness. No axiom
  declaration or placeholder proof. Not an unconditional
  proof of the paper's negative theorem.
- Paper09.WeakFCPDiagonalAudit (74855fa), integration
  (b202c94), CI (531fd1f), eight new checks.

Next: inspect #213 and latest CI, repair weighted/position
and concrete language code before expanding the witness
proof. Prove KYCategoryWitness by extracting mirror loops,
deriving category/frame shapes and bounding diagonal yields.
Positive grammar and closure identities, coarse refinement,
Algorithm 3 extension remain. No manuscript edits or merge.

## 09 phase 37 (2026-11-29)

Resumed after the separate manuscript PR #187 was merged into main
(829a36941c4e4099cab64067db9486f8007317af). The main English
TeX blob c6d0854ffc4aa68daf511d1e73fb7f0edf06db8b includes the
Lean-verified sharper primal bound; no changes to main in this phase.

Runs #213 (46251989293) and #219 (46252400686, job 141313377021):
all ten WeightedOgdenAudit declarations passed, with individual
axiom lists checked (only subsets of propext, Classical.choice,
Quot.sound). WeightedDerivation, WeightedHistory, WeightedOgden,
AbsorbingRestriction and FiniteFrameObstruction compiled.
Latest complete green baseline still #191, because the arbitrary
position and concrete witness builds failed.
- PositionOgden errors at lines 76 and 116: specify original R
  for erased CostDerives.nonterminal; use implicit List.map_append
  via simp. Fixed in 0782ad3.
- WeakFCPWitness errors at lines 158,161,166,171,175: expose
  Plain goal before rewriting, use simp [Plain] for singleton
  goals rather than decide on a folded predicate. Fixed in
  635c5dd. These repairs require new CI.
- Reopened current main appendix negative direction, and original
  KY2017 Lemma 7/13 (project reader 04, author manuscript pp.8–11).
  Frame shape follows solely from a dollar-containing yield of
  shape u $ z with u in V and z in V0, independently of pumping.
- Families.WeakFCPFrameShape (1af993b): Lprime words containing
  dollar have form v $ tail (v in V, tail in V0 or V0 c^k % f^l);
  unique separator split with dollar-free prefixes; removing a
  V0 prefix preserves the tail shape. dollar_yield_frame_shape
  establishes OldFrameShape for all frames of a category with
  such a yield. Proof code pending CI, not yet a verified
  discharge of KYCategoryWitness. Five new axiom checks in
  Paper09.WeakFCPFrameShapeAudit (c51cccb), integrated (594a07a),
  independent CI step (e1272b2).
- Next: recover new CI, fix actual errors in PositionOgden,
  WeakFCPWitness and dependent modules. Derive frame shape
  in the witness existence proof from this lemma rather than
  re-proving it. Main remaining mathematics: category shape
  using nested mirror pumping, bounded diagonal yields using
  marked pumping, positive grammar closure identities, coarse
  refinement, and Algorithm 3 extension. No manuscript edits
  or merge of PR #186.

## 09 phase 38 (2026-11-29)

Run #221 (46254150507, job 141318861579) passed the independent
WeightedOgdenAudit and PositionOgdenAudit. Individual logs for
all eight PositionOgdenAudit declarations checked: only standard
axioms (subsets of propext, Classical.choice, Quot.sound).
In particular position_ogden is now verified for arbitrary
Boolean-marked positions. Finite-frame obstruction audited.
WeakFCPWitness and WeakFCPDiagonal compiled.
Run #226 (46254444701, job 141319759921) repeated those successes.
No full green yet; #191 remains the full-library baseline.

CI repairs:
- NestedPumping line 21: unfold LocalContext explicitly (c45ad43).
- WeakFCPTransfer lines 73,89,95: Boolean associativity,
  equality symmetry, use indicator_marked_iff for the complement
  on nonempty words (87fc30d, e4fe39d).
- WeakFCPFrameShape line 124: dollar-count sum normalization by
  omega (1c25085). This was its sole reported error in #226.

Read KY2017 Lemma 7, footnote 3 and Lemma 13 directly in project
reader 04 (author manuscript pp.8–11), and current main.tex
negative direction lines 1754–1773, blob c6d0854ffc4aa68daf511d1e73fb7f0edf06db8b.
KY invokes context-freeness to bound the diagonal exponent after
establishing the category shape. New proof code makes this step
explicit, independently of the mirror extraction.

- Families.WeakFCPBoundedDiagonal (7c49a28, 4c4dd95):
  project c,d,e to ordered ranks 1,2,3, ignoring other letters.
  Every word of a category satisfying CategoryShape has a
  nondecreasing projection and equal counts of c,d,e. A doubled
  pump piece can contain at most one of these three letters;
  two pieces cannot add positive equal counts of all three.
  Applying the verified weighted_ogden with weight 1 on d and
  0 elsewhere yields category_diagonal_bound: n <=
  max(rho,1)^|N| for every u c^n d^n e^n z in the category.
  Assumes CategoryShape; does not prove that shape exists.
- Families.WeakFCPShapeReduction (7cbe988): KYMirrorCategory is
  the remaining existence proposition, asserting a category
  satisfying CategoryShape with a yield u $ z (u in V,z in V0).
  Derive the frame shape and bounded diagonal index, obtaining
  KYCategoryWitness_of_mirror and weakFCP_not_typed_of_mirror.
  Both are conditional and unverified, no axiom declaration.
- Six new independent checks (636cf9a), integrated (b216f22),
  CI (d8112c5). Runs #228 (46255092355) and #233 (46255352829)
  in progress at last check.

Next: inspect new CI results, repair any failures. Prove
KYMirrorCategory by nested mirror pumping, then positive
weak-FCP grammar and closure identities and coarse refinement.
Algorithm 3 extension remains unverified. No manuscript edits
or merge of PR #186.

## 09 phase 39 (2026-11-29)

Run #228 (46255092355, job 141321807225) passed the independent
NestedPumpingAudit, as well as both Ogden audits. WeakFCPTransfer
failed on recursive simp with eq_comm (line 89); repaired using
local or_congr and eq_comm in ebfa12f. FrameShape error in this
run predates the omega repair. Run #233 (46255352829,
job 141322595770) still running at last check; no result yet for
bounded diagonal theorem. Last full green baseline #191.

Reopened original KY2017 Lemma 7, footnote 3, and Lemma 13 in
Project reader 04, pp.124–127 (author manuscript pp.8–11).
The original argument uses successive markings of the SAME
derivation tree. Three unrelated language-level Ogden applications
do not themselves establish the required nested shape. Chosen
alternative proof strategy: follow the distinguished dollar spine;
side subtrees cannot vary the a/b counts without changing the
mirror on the opposite side. Bound side contributions, then extract
disjoint repeated labels in the successive pure a and b blocks.
The repeated-label extraction and resulting category-shape proof
are still outstanding; this is not a claim of a defect in KY.

New source, pending CI:
- CFG.MarkerSpine (ea18cb7): locate a specified terminal in
  actual cost-indexed RHS derivations, extract MarkerSpine from
  a node yield, and recover its yield and a genuine reaching
  context to the terminal-emitting bottom node. Keeps all
  sibling realizations; no normal form required.
- CFG.RestrictedWeightBound (a71afc2): if weight is constant
  on all yields of a category restricted to an allowed alphabet,
  weighted pumping bounds that weight by max(rho,1)^|N|.
  Pump-down retains the allowed alphabet. rhs_weight_bound
  supplies a linear RHS bound from uniform bounds on its
  nonterminal yields.
- Families.WeakFCPMirrorInvariant (8c57ca8): a V $ V0
  word in Lprime necessarily belongs to L1; unique separator
  cut identifies its mirror. eraseHash preserves counts of
  non-hash letters. left_mirror_weight_bound derives the
  restricted invariant and bound for a subtree to the left
  of dollar with a fixed right mirror. The symmetric right
  bound, extraction of two independent loops on a single
  spine, and resulting CategoryShape still need proof.
- Seven general and five mirror-specific axiom checks in
  MarkerSpineAudit (2f76692) and MirrorInvariantAudit (4e1d49c),
  integrated (363257e), independent CI steps (c80844f).

Next: recover actual #233 and newer CI errors; repair before
further integration. Complete spine-based mirror extraction
or another rigorous proof of KYMirrorCategory, positive grammar
closure identities, coarse refinement and Algorithm 3 extension.
No changes to manuscript/main, no merge of PR #186.

## 09 phase 40 (2026-11-29)

Run #233 (46255352829, job 141322595770) passed the frame-shape
audit; Run #240 (46256153147, job 141325094796) passed all
independent audits through WeakFCPTransfer, WeakFCPDiagonal,
WeakFCPFrameShape and MarkerSpineAudit. Inspected the individual
axiom lists for all declarations in these four audits: only
subsets of propext, Classical.choice, Quot.sound.
In particular weakFCP_not_typed_of_KY is now checked, but has
the explicit KYCategoryWitness premise. MarkerSpine and
RestrictedWeightBound are verified reusable modules.
Full-library baseline remains #191.

Run #240 remaining errors:
- WeakFCPBoundedDiagonal line 94: simp unfolds projection
  before using the V/V0 lemmas. Explicit rewrites in 9bd27a9.
- WeakFCPMirrorInvariant lines 35,37: eliminate False explicitly
  in the L4/L5 cases of mirror_cut (77a4b3e).
- WeakFCPShapeReduction blocked by bounded diagonal dependency.

Reopened KY2017 in project reader 04, pp.124–127 (author
manuscript pp.8–11), including actual Lemma 7 decomposition
and Lemma 13. The two independent positive pure-letter loops
must precede the remaining dollar-containing category on the
same path. No claim of a flaw in the original theorem.

New proof code pending CI:
- right_mirror_weight_bound (d92f570) extends left-side bound
  to a V0 yield strictly right of dollar; both use the
  restricted invariant theorem.
- CFG.BoundedMarkerSpine (3f62572): MarkerSpine augmented by
  a cap on the weight of every left contribution including
  the bottom rule; LeftSpineHistory retains genuine outer and
  local contexts for labels recorded on positive-weight steps.
  bounded_marker_spine_pump extracts a repeated label with
  positive left weight if total left weight exceeds
  (|N|+1)*cap. The inner bounded spine is retained, not just
  its yield, so future extraction can use the same path.
  Conditional on the per-edge cap; the cap still needs to be
  established for actual mirror spines using side-subtree
  bounds, and extraction must be localized to pure blocks
  (boundary-crossing edges handled separately). This does
  not yet prove KYMirrorCategory.
- MarkerSpineAudit extended (344797c) by five checks and
  MirrorInvariantAudit extended (a887105) by one.
- Runs #243 (46257448781) and #246 (46257651097) in progress
  at last check.

Next: inspect actual CI logs, especially bounded diagonal and
new path extraction. Connect left/right off-spine bounds to
each rule contribution, localize extraction to initial a and
following b blocks, and derive CategoryShape. Positive
weak-FCP grammar and closure identities, coarse refinement,
Algorithm 3 extension remain. No manuscript/main changes,
no merge of PR #186.

## 09 phase 41 (2026-11-29)

Run #243 (46257448781, job 141329231445, commit 77a4b3e)
passed all independent audits including WeakFCPBoundedDiagonal,
WeakFCPShapeReduction, MarkerSpineAudit and MirrorInvariantAudit,
and integrated Paper09.Audit. Full library build and guard were
not yet complete at last check. Individual final axiom log
inspection pending; #191 remains last confirmed fully green.
#246 (46257651097, job 141329851371) still in progress, so no
confirmed bounded-spine or symmetric right-bound audit yet.

Reopened KY2017 author manuscript pp.8–11 in project reader
04 (PDF pp.124–127), including Lemma 7's actual derivation and
footnote 3. The pure a and b repeated contexts and a retained
dollar-containing inner category require more than an arbitrary
positive-weight loop. The original proof is not asserted flawed.

New source pending CI:
- CFG.RestrictedRhsWeight (0bff28b): restricted invariant for
  an entire mixed RHS realization implies weight <=
  rhs.length * max(rho,1)^|N|. Induction fixes the other
  sibling yields and applies the checked restricted invariant
  bound to each nonterminal. Avoids reconstructing individual
  sibling reaching contexts.
- Families.WeakFCPMirrorSpine (37e42de, 4f14064):
  mirror_rule_prefix_bound fixes the suffix containing dollar
  and the right mirror, replaces only the left RHS forest,
  and derives a constant count for its realizations over V.
  mirror_spine_bounded inducts over an actual MarkerSpine with
  reachable outer context over V x V0; per-rule left weight
  <= rho*max(rho,1)^|N|, including terminal-emitting bottom.
  mirror_word_left_pump connects a genuine mirror word of
  sufficiently large left count to LeftSpinePump, with retained
  inner spine. These are proof sources, not confirmed results.
  The pump need not be confined to a chosen block; localization,
  matching right pump and extraction of successive pure loops
  and the final category shape remain.
- MirrorSpineAudit (61e7a90), integration (fffc81f),
  independent RestrictedRhsWeight and MirrorSpineAudit CI
  steps (e600dc8).

Next: recover #243 final logs and #246 errors before extending
the proof. Establish localization to pure blocks, matched
right-side loop shapes and the inner category constraints of
KYMirrorCategory. Positive weak-FCP grammar and closure
identities, coarse refinement, Algorithm 3 remain. No changes
to manuscript/main or merge of PR #186.

## 09 phase 42 (2026-11-29)

Run #243 (46257448781, job 141329231445, commit 77a4b3e8c43b1252cfa48762112c3621f3634f9f)
fully green: all independent audits, integrated Paper09.Audit,
full library build and textual guard succeeded. New full green
baseline replaces #191. Run #246 (46257651097, job 141329851371)
confirmed individual axiom lists for all six BoundedDiagonal
and all six MirrorInvariant declarations: only standard axioms
(subsets of propext, Classical.choice, Quot.sound). Both left
and right mirror weight bounds verified. #246 failed solely
on append associativity in BoundedMarkerSpine line 101,
fixed by simp only [List.append_assoc] after rewriting hq
(0d69c93). The dependent actual mirror spine audit #252
(46258314969, job 141331962514) still running at latest check;
it predates the fix.

Read exact KY2017 author manuscript pp.8–11 in project
04_Residual_Structure_Canonical_CFGs_and_Strong_Learning_v3.pdf,
PDF pp.124–127, using pdftotext. Lemma 7 and footnote 3
require pure a and b loops in the same derivation of
a^p b^p # a^p $ a^p b^p a^p; Lemma 13 uses the resulting
category shape for Lprime. No defect asserted in original.

New code pending CI:
- CFG.PurePrefixSpine (6860290): PureWord, pureWord_weight,
  replicate_weight, pure_prefix_cut. If a left contribution
  has weight < n, weight(s)=1, and it is a prefix of
  s^n ++ tail, it lies entirely in that block. Refined
  positive-weight history induction proves
  pure_prefix_spine_pump: for n>(|N|+1)*cap the pump
  prefix and loop are pure s, and the retained inner spine
  still has a positive remainder of the chosen block
  followed by the exact original tail. No fresh derivation.
- Families.WeakFCPMirrorLoop (fad2736): compare zero and
  one iterations using mirror_count to show that both loop
  pieces have equal counts for every non-hash letter.
  If the left piece is pure a or b and right piece lies
  in V0, mirror_loop_matching gives exact equality r=l.
  Assumes the two displayed mirror words are in Lprime;
  still need connect to extracted contexts. Seven checks
  in PurePrefixSpineAudit (ce1b028, 41406f4), integration
  (07a1c19), independent workflow step (5a59bf6).

Next: inspect #252 and latest CI; repair reported errors.
Prove a boundary-crossing descent lemma allowing at most cap
letters of the next block to be lost, then apply pure-prefix
extraction successively to a and b on one retained path.
Handle hash boundary and derive the actual KYMirrorCategory
shape using opposite imbalance contexts. Positive weak-FCP
grammar/closure identities, coarse refinement, Algorithm 3
remain. No manuscript/main changes or merge of PR #186.

## 09 phase 43 (2026-11-29)

Resumed in ChatGPT against main f8c2f49a334d8806731afac7f2fe3881446b853f
(TeX blob c6d0854ffc4aa68daf511d1e73fb7f0edf06db8b) and
bootstrap dc4212c25db660b7e091649a556d3fe2f6143e61.
Reopened KY2017 Lemma 7, footnote 3 and Lemma 13 in reader 04,
PDF pp.124–127 (author manuscript pp.8–11).

Run #252 (job 141331962514) completed failure at the old
BoundedMarkerSpine line 101; the known associativity repair
0d69c93 postdates that run. Independent restricted RHS weight
and mirror invariant checks passed in #252. Run #261 was
still in progress when checked. Last confirmed complete green
baseline remains #243 (77a4b3e).

New source, pending CI:
- CFG.SpineBoundary (eb75dba, 736072b): generic list prefix
  cut/cross dichotomy; bounded_spine_drop_prefix descends along
  the same bounded marker spine beyond an arbitrary left prefix
  and loses at most cap letters of the following pure block,
  with an exact local context and retained inner spine.
  two_pure_prefix_spine_pumps extracts the two successive
  positive pure-letter loops using one common weight and cap.
  Requires n>(|N|+1)*cap and k>(|N|+1)*cap+cap.
- Families.WeakFCPDoubleSpine (941bd10): simultaneous a/b
  weight on one actual dollar spine; per-rule bound
  2*rho*max(rho,1)^|N| follows from the two separate prefix
  bounds. mirror_word_ab_spine produces the bounded initial
  spine for any mirror word of the required alphabet shape.
- Eight new axiom checks in PurePrefixSpineAudit (fd6ef6e,
  f478d04, b68bc41); existing CI step includes these imports.
  All new proof scripts are unverified until CI; no placeholder
  tactics or project axioms introduced. No local Lean binary
  available in this ChatGPT environment.

Next: inspect CI errors, repair new sources; apply two-block
extraction to the specific mirror word, prove matching right
loops via mirror_loop_matching, extract the inner category
past the hash boundary, and derive CategoryShape with the
two independent imbalance contexts. Then discharge
KYMirrorCategory and finish positive grammar/closure
identities, coarse refinement and Algorithm 3 extension.
No manuscript edits, no main changes, no PR #186 merge.

## 09 phase 44 (2026-11-30 JST)

Resumed at eb26a0b. Current main 333413c23e951bb9eb12d5f71bd8761eb7984348,
English TeX blob 976cd9e52fedfeac0ad1934bb930a8a9c0fa79e6.
Reopened appendix (b), weak-FCP negative direction. No manuscript
change in this phase.

Runs #261, #263, #264, #266, #267 ended in failure. Latest #267
(46259591452, job 141335970323) passed all independent audits up to
the pure-prefix audit, including actual mirror-spine bound. The
only reported error was PurePrefixSpine.lean:108:8 "No goals to be
solved" (rw already closed the equality). Fixed in 5c964f8.
#268 (46288013388) in progress at last check; #270 (46288252772)
queued. Last confirmed complete green baseline remains #243.
No new successful kernel check for Phase 43/44 yet.

New source pending CI:
- Families.WeakFCPNestedMirror (d8ac013, adf2afb, 7f0e6c6):
  mirror_loop_matching_of_reach obtains equality of the two halves
  of a pure a/b loop from actual grammar membership at iterations
  zero and one. ky_mirror_input constructs the specific long mirror
  word a^n b^n # a^n $ reverse(eraseHash(prefix)).
  KYLoopWitness packages two nested independent positive pure loops,
  the intermediate a*b* context, the subsequent b*#a* context,
  matching right halves, and an actual dollar-containing inner yield.
  ky_loop_witness derives this package using the common a/b cap,
  two_pure_prefix_spine_pumps and a further bounded_spine_drop_prefix
  crossing the hash. No assumed shape of the right derivation path.
  Three new axiom checks in PurePrefixSpineAudit (3dc85a5).
  All new statements are candidate proof scripts, not confirmed
  kernel results. No project axioms or placeholder proofs added.

Next: recover #268 and later CI errors; fix SpineBoundary,
WeakFCPDoubleSpine and WeakFCPNestedMirror if required. Derive
two reaching contexts with opposite initial a/b count imbalance
from KYLoopWitness, then prove CategoryShape (including exclusion
of percent-containing completions using nonempty right suffix).
Discharge KYMirrorCategory, then positive grammar/closure identities,
coarse refinement and Algorithm 3. No main changes or PR merge.

## 09 phase 45 (2026-11-30 JST)

Resumed at 56c9972; main still 333413c23e951bb9eb12d5f71bd8761eb7984348.
Runs #268, #270, #272 completed failure. Run #272
(46288364824, job 141426061608) built PurePrefixSpine and
WeakFCPMirrorLoop, and failed parsing SpineBoundary lines 52
and 105 (untyped existential binders before typed binders).
Fixed in ef06393. No errors of later dependent proofs were
reported because their builds were blocked. Run #273
(46295040306) in progress at last check. Last fully green
baseline remains #243.

New proof sources, pending CI:
- Families.WeakFCPImbalance (fd3c3e9): exact first-block counts
  under two independent loop iterations; construct reaching
  contexts w# a^m _ z with w in V0, z in V0 nonempty, and
  strictly opposite count imbalances. Retain same dollar yield.
  ky_imbalance_of_loops uses KYLoopWitness, not a new axiom.
- Families.WeakFCPContextExclusion (75ba53a): first-hash
  uniqueness identifies initial blocks of L2/L3; nonempty
  a/b suffix excludes L4/L5; positive/negative imbalances
  force completions into L1 union L2 and L1 union L3 respectively.
- Families.WeakFCPCategoryShape (3da55a6, 384caed):
  trim_protected_middle strips V/V0 contexts without consuming
  a protected nonempty middle (dollar or diagonal); explicitly
  handle the empty diagonal. Compare the two completions:
  dollar case gives V $ V0, other case forces d/e counts equal
  and hence a diagonal c^i d^i e^i. category_shape_of_imbalance
  proves the required category shape from the constructed
  contexts. ky_mirror_category and weakFCP_not_typed remove
  the explicit KYMirrorCategory premise in the candidate
  source (not yet a machine-verified unconditional theorem).
- Sixteen added axiom checks in PurePrefixSpineAudit
  (9ef254c, f17adbcd, 98caf65). Latest audit run #279
  (46295484801) in progress. No new project axioms or
  placeholder proofs in authored code.

Next: read #273/#279 actual errors and repair in dependency
order; verify each new declaration's axiom output and full
library build before claiming negative direction complete.
Positive weak-FCP grammar/closure identities, coarse typing
refinement and Algorithm 3 remain. No changes to main or TeX,
no merge of PR #186.

## 09 phase 46 (2026-11-30 JST)

Resumed at 8a580dc; main still 333413c23e951bb9eb12d5f71bd8761eb7984348.
Run #273 (46295040306, job 141446983824) passed independent
audits through MirrorSpineAudit, including mirror_spine_bounded
and mirror_word_left_pump (individual axiom lists inspected:
propext, Classical.choice, Quot.sound). PurePrefixSpine and
WeakFCPMirrorLoop built. SpineBoundary now passed parsing but
line 75 failed to identify LocalContext with ReachingContext
from singleton initial set during simp. Repaired by explicit
unfolding of LocalContext (e39b51c). No later error was exposed
in that run. Latest full green baseline still #243.
#279 and #280 had not completed at latest check.

To avoid hiding errors in the logically independent final half
behind the loop-extraction build, split the dependency chain:
- WeakFCPImbalanceInterface (e4847ef): moved KYImbalanceWitness
  and powWord_V0 into a shared module, no statement changes.
  Rewired NestedMirror and Imbalance (0ffc030, 635e352);
  normalized count associativity in the latter.
- WeakFCPContextExclusion now depends on the interface, not
  on the actual pumping construction (a7d96a9).
- WeakFCPCategoryCore (08a3630, f79ebcb): isolated conditional
  category_shape_of_imbalance and the language/word-cut lemmas.
  Added protected_count to strip V/V0 contexts at the count level
  without simplification expanding the protected prefix; use
  explicit append-membership elimination for dollar.
- WeakFCPCategoryShape (4699db1) is now final assembly only;
  unchanged unconditional theorem statement and proof dependency.
- CategoryShapeCoreAudit (1ac3706): eleven axiom checks, ten
  re-audits plus protected_count. Workflow (31595b8) runs this
  independently immediately after dependency setup and preserves
  all other independent audit steps even on failure. Full build
  is still gated on success; no relaxation of axiom guard.
  Run #286 (46295955307) in progress when checked; it predates
  final grouped membership cleanup f79ebcb.

No new kernel result for SpineBoundary or downstream modules
claimed. No new axioms or placeholder proof tactics authored.
No local Lean/lake binary available. No TeX or main edits,
no PR #186 merge. Next: collect actual #286 and newer errors
in independent category core and SpineBoundary; repair both
chains, inspect individual axiom output and full build.
Then positive weak-FCP grammar/closure, coarse typing and
Algorithm 3 remain.

## 09 phase 47 (2026-11-30 JST)

Resumed at 30364bf. CI #288 (46296036107, job 141450123197)
completed failure, but now successfully built:
- WeakFCPImbalanceInterface (independent interface)
- CFG.PurePrefixSpine and WeakFCPMirrorLoop
- CFG.SpineBoundary (including two_pure_prefix_spine_pumps)
- WeakFCPDoubleSpine (common a/b weight cap and actual spine).
This confirms kernel compilation of the generic same-spine
two-block extraction and concrete common weight bound; their
individual axiom printouts remain pending because the aggregate
audit imports later failing modules. Full-green baseline #243.

#288 reported exactly four distinct source errors:
- WeakFCPContextExclusion line 41: positive length vs singleton
  length lower bound; use Nat.succ_le_of_lt (8c8ccfc).
- WeakFCPNestedMirror line 91: rw does not match folded powWord;
  explicitly type the equality and transport membership.
- line 116: normalize powWord in simpa with append associativity.
- line 156: t++r in V0 is not t in V0; apply V0_parts one more
  time. All three NestedMirror repairs in ed22358.
No further errors yet exposed by #288; CategoryCore and Imbalance
were blocked by the above dependencies.

Run #289 (46298240695) in progress at last check. Move the full
PurePrefixSpineAudit to immediately after the independent
CategoryShapeCoreAudit (2f6693b); keep every prior independent
audit, full build success gate and textual axiom guard intact.
This shortens feedback for both remaining proof chains.
No new axioms or placeholder proofs, no manuscript/main edit,
no merge of PR #186. Next: inspect latest early audits, fix
actual errors in CategoryCore/Imbalance and final assembly,
inspect the unconditional theorem's axiom list and full build.
Positive witness grammar/closure and Algorithm 3 remain.

## 09 phase 48 (2026-11-30 JST)

Resumed at c87132c. Current main 9e0c76125aa56f4e0d3a1485522cf9c74402c7d3
records separate reverse-gap exploration, no manuscript change;
English TeX blob remains 976cd9e52fedfeac0ad1934bb930a8a9c0fa79e6.
Read current appendix (a), table tab:weak-spp and KY2017
Lemma 8/12 directly (project reader 04, PDF pp.125–127).

CI #289 and #291 still running at last check; both failed
the independent CategoryShapeCoreAudit, #291 also failed the
aggregate negative audit. GitHub job logs on unfinished jobs
returned BlobNotFound (404); detailed new errors not yet accessible.
No new negative theorem verification claimed; last fully green
baseline #243. Last known successful SpineBoundary and DoubleSpine
compilation #288.

Started independent positive direction, exact original grammar:
- WeakFCPPositiveGrammar (239c383): twelve nonterminals,
  all productions of KY2017 Lemmas 8/12 with S1 -> @,
  initial set {S1,S2,S3,S45}, intended yield sets for each
  and exact frame sets of the current manuscript table.
  FiniteRulePresentation, at most two frames and union of
  intended initial yields = Lplus; actual grammar equality
  is a separate obligation.
- WeakFCPPositiveMirror (a4fcdd1): candidate exact S1 yield
  L1 union L1at, soundness via closed family and completeness
  via induction over arbitrary V prefix.
- CFG.UniformWrapping (c269637): exact least-closed yield
  for one nonterminal with epsilon base and single terminal
  wrapping production in arbitrary CFG.
- WeakFCPPositiveBlocks (f9cc474, d35bc7f): candidate exact
  H,E,C,J yields by uniform wrapping. These plus S1 give
  five of twelve actual yield equality proof scripts;
  Q,F,S2,S3,T,U,S45 still outstanding.
- WeakFCPPositiveAudit (8c2a0b3, 47677dd), eleven axiom
  checks, integrated into Paper09.Audit (24adce6).
- Workflow (96f4698) adds separate short focused job
  weak-fcp-focused, checking conditional category core,
  complete negative direction and positive witness
  independently after cache setup. Full build job and
  all existing guards unchanged. First run #295
  (46298690569) in progress; later positive block commits
  require a newer run. No local Lean executable.
All new positive proofs pending CI, no project axioms
or placeholder proofs authored. No change to TeX/main or
merge of PR #186. Next: obtain focused job logs, fix
actual negative and positive errors, check axiom lists.
Finish all actual yield equalities, frame closure identities,
coarse product typing, Algorithm 3.

## 09 phase 49 (2026-11-30 JST)

Resumed at 2f9b1ab. Main 6a935920600fcd1b0ad3e06186f880842b036117
records separate reverse-gap exploration (Lemma S).
CI #300 (46298868629; focused job 141458945901) completed:
positive witness audit succeeded, all eleven axiom lists inspected,
using only propext, Quot.sound, and (finite presentation)
Classical.choice. Exact yields S1, H, E, C, J and generic
uniform_wrap_yield verified, as well as finite rule presentation,
frame cardinality and union of intended initial languages.
This is five of twelve exact yield equalities, NOT the full
positive witness or its closure proof.

Negative #300 built WeakFCPContextExclusion and
WeakFCPNestedMirror, including ky_loop_witness. Two distinct
remaining source errors:
- CategoryCore line 177, trim_diagonal_completion returns a
  fixed i, while CategoryShape asks for existential i.
  Repackaged witness (2540dff).
- Imbalance line 97, parser ambiguity at 0<i →.
  Explicit Nat binders and spaced comparison (2925d27).
  Later lines in this proof were blocked by the parser error.
Both fixes pending CI #301 (46349064059).
No unconditional negative theorem axiom audit yet.
Last fully green baseline remains #243.

Positive additions pending CI:
- WeakFCPPositiveT (13cdda9): exact T=V0 by closed family
  and reverse-list induction.
- WeakFCPPositiveU (9472245): completeness of U using
  E e T and T c C bases and induction on simultaneous
  e/c exponent, preserving inequality. Soundness still needed.
- WeakFCPPositiveAudit (9bb4868): four additional axiom checks.
No new project axioms or placeholder proofs authored.
No changes to main or manuscript; no merge of PR #186.
Next: obtain focused job #301/newer error logs and repair
negative chain; finish U soundness, Q balanced decomposition,
F, S2, S3, S45 exact yields, frame closure identities,
coarse typing, Algorithm 3.

## 09 phase 50 (2026-11-30 JST)

Resumed at 42b41b2. Main 631e7e2609a73a70097c628b8a40b73b3964b634
records separate reverse-gap status summary.
CI #305 (46349233365, focused job 141618649885) completed.
CategoryShapeCoreAudit passed all eleven axiom checks,
including category_shape_of_imbalance, standard axioms
only (propext, Classical.choice, Quot.sound or subsets).
NestedMirror also built. Positive audit passed all fifteen
checks, including exact T yield and U completeness, with
standard axioms only. Six of twelve exact yield equalities
now verified (S1,H,E,C,J,T); U completeness verified.
Only remaining reported negative source error: Imbalance
line 115 parser ambiguity at 0<i :=. Fixed all unspaced
0<variable comparisons in 2a75bb1. Code after the parse
error remains untested. #306 (46356397144) in progress
at last check. Last complete green library baseline #243;
unconditional negative theorem not yet confirmed.

New positive candidate proofs:
- WeakFCPPositiveU (005443a): soundness using a closed
  family changing only U and retaining actual other
  least-closed yields, justified by verified completeness.
  Cases E e T, T c C and e U c. Adds positive_U_yield.
- WeakFCPPositiveQ (8847740): balanced concatenation and
  wrapping, soundness via closed family; generic recursive
  binary_first_crossing lemma decomposes a strict surplus
  word at the first selected surplus letter after a balanced
  prefix (both orientations). Completeness recursively
  decomposes nonempty balanced words into a Q b Q or b Q a Q.
  Termination by word length. Adds positive_Q_yield.
- Positive audit expanded with four checks (113348c).
  New U soundness and Q proofs pending CI; no claim of
  verification. No new project axioms or placeholder proofs.
No changes to main/TeX or merge of PR #186.
Next: inspect focused #306/newer diagnostics, fix final
negative proof and new U/Q proof errors, then exact F,
S2, S3 and S45 yields, closure identities, coarse product
typing, Algorithm 3.

## 09 phase 51 (2026-11-30 JST)

Resumed at df266e3; main unchanged at 631e7e2.
**Negative weak-FCP direction verified unconditionally.**
CI #306 (46356397144), focused job 141641377722, completed
SUCCESS. Inspected actual job log:
- two_pure_prefix_spine_pumps, ky_loop_witness,
  ky_mirror_category, weakFCP_not_typed all depend only on
  [propext, Classical.choice, Quot.sound].
- ky_imbalance_of_loops depends only on [propext, Quot.sound].
- PurePrefixSpineAudit built successfully.
No remaining KYMirrorCategory premise for negative theorem.
Full build job still running at last check; do not infer full
library green. This verifies the negative half of the concrete
weak-FCP nonmonotonicity witness, not the entire proposition.

Positive proof candidates added (pending CI):
- WeakFCPPositiveF (2e37051): exact F yield, completeness by
  reverse-list induction, soundness via closed family.
- WeakFCPPositiveS45 (51fc42c, 54e3507): exact S45 yield
  for L4 union L5. Two base derivations, arbitrary V prefix
  and f suffix; soundness by closed family and exact U yield.
- WeakFCPPositiveAudit extended (ee647f3, 81a7b19).
Six of twelve yield equalities verified, four additional
candidate equalities U,Q,F,S45 authored; S2/S3 remain.
CI #310 still running, negative audit in progress at last
check; later F/S45 commits require newer runs.
No new project axioms or placeholder proofs authored.
No change to main/manuscript or merge of PR #186.
Next: collect positive U/Q/F/S45 diagnostics, repair, prove
S2/S3 exact yields (binary surplus decomposition, hash tail
prefixing), then frame closure identities and coarse typing.
Algorithm 3 still outstanding.

## 09 phase 52 (2026-11-30 JST)

Resumed at ee283e4. Main 66badcdb3defab5c4650aa86911dd5218526ed69
is separate reverse-gap exploration, not changed here.
CI #310 (46356570700 focused job 141641951485) reconfirmed
the unconditional negative theorem's standard axiom list.
WeakFCPPositiveU compiled, so seven of twelve exact
yield equalities now compiled (S1,H,E,C,J,T,U); individual
U equality axiom print pending aggregate audit, blocked by Q.
#316 (46357059208 focused job 141643498144) likewise
confirmed U compilation and negative audit success.
#306 full Paper09.Audit step 34 passed; full library build
step 35 still running at last check.

Repairs from real logs:
- Q #310/#316: explicit Balanced target, normalize nil,
  preserve s,t by subst x instead of rcases ... rfl,
  explicit RHS realization before leastClosed_closed,
  replace broad simp_all termination tactic with simp_wf
  and length arithmetic (67b36d6).
- S45 #316: two list cons/empty append normalization
  errors at lines 24 and 53 repaired (4e63ccd).
- F still blocked by Q; no new F error known.

New candidate proofs (pending CI):
- WeakFCPPositiveSurplus (0f80249): generic nonterminal
  prepending, favored-letter surplus prefix generation
  using balanced Q and first-crossing decomposition,
  S2/S3 specializations, arbitrary HashTail prefix via F.
- WeakFCPPositiveS23 (4a035bc): shared V0 suffix generation
  and both completeness inclusions S2 and S3. Soundness
  inclusions remain; not exact yield equalities yet.
- Positive audit imports S23 and adds four axiom checks
  (7009da3).
No new project axioms/placeholder proof tactics authored.
No main/TeX changes or merge. Next: collect latest focused
logs, fix Q/F/S45/Surplus/S23, prove S2/S3 soundness;
then full exact grammar language, frame closure identities,
coarse typing, Algorithm 3.

## 09 phase 53 (2026-11-30 JST)

Resumed at 3fd6a74; main unchanged at 66badcd.
CI #306 (46356397144) both jobs completed SUCCESS,
including full library build and audit/guard. New full-green
baseline 2a75bb1dd4ca164beca6f8cd1405c3f16ee61c50.
Unconditional negative direction remains verified.
#317 (46357839142, focused job 141645983979) exposed
Q residual count associativity and termination failures;
old S45 errors were from the pre-4e63ccd snapshot.
Q fixed via explicit strong induction on length (2a96a13),
with congrArg List.length on decomposition equalities.
Analogous surplus prefix proof moved to explicit strong
induction (1721080), not yet tested.
#322 (46358063419) at last check passed both negative
audits, positive audit still running.

New candidate proofs (not yet CI-verified):
- WeakFCPPositiveS23Sound (c61641b): both soundness
  inclusions and exact S2/S3 yields, using preservation
  under Q, favored letter and arbitrary binary suffix,
  and moving the old prefix into HashTail on F prefix.
- WeakFCPPositiveExact (cd52085): combines all twelve
  equalities and actual grammarLanguage = Lplus.
- Positive audit expanded (5cbb1aa), four checks for
  exact S2/S3, combined yields and grammar equality.
All twelve exact yield equality scripts now authored;
seven compiled in previous snapshots, five pending.
No new project axioms or placeholder proof tactics.
No main/TeX change or PR merge.
Next: collect latest focused logs, fix strong induction,
F/S45/Surplus/S23Sound/Exact as necessary, verify all
axiom lists, then frame closure identities, coarse typing
and final positive weak-FCP theorem. Algorithm 3 remains.

## 09 phase 54 (2026-11-30 JST)

Resumed at 0bf807b. Main unchanged at 66badcd.
CI #322 (46358063419, focused job 141646695860) confirmed
negative audits and compiled WeakFCPPositiveS45 after the
two normalization fixes, as well as the prior U module.
Thus eight of twelve exact yield equality scripts have
compiled: S1,H,E,C,J,T,U,S45. Q errors in that snapshot
are the earlier termination errors, before phase 53
strong induction rewrite; F/S23 blocked. Full-green
baseline #306 remains. #327 (46358691167) is still in
progress at last check, testing the phase 53 rewrite.
No new actual Q error available yet.

Re-read current TeX appendix, lines 1729–1825, in
particular strong nonterminal frame identities and the
nullable S2/S3 and typed refinement obligations.
New candidate module WeakFCPPositivePercentFrames:
- 81bdc12: excludes f from L123 and L1at; isolates
  f/percent branch, proves removal of a trailing f
  and exact singleton-frame S45 identity and closure.
- e03e34d: exact T frame iff dollar x a percent belongs
  to Lplus iff x in V0, by first-dollar cut and trailing
  percent/a constraints. Explicit reverse cancellation.
- 8844fd7: five additional axiom checks in positive audit.
Both frame identities use exact infinite-language
definitions, not a bounded enumeration. Pending CI.
No new project axioms/placeholder proof tactics authored.
No changes to main/manuscript or PR merge.
Next: collect #327/newer diagnostics for Q, F, S23,
Exact; repair new frame proofs if needed. Finish U,
Q/F/H/E/C/J strong identities, S1/S2/S3 weak closure
identities, coarse product typing and Algorithm 3.

## 09 phase 55 (2026-11-30 JST)

Resumed at e5968f2; main unchanged at 66badcd.
CI #327 (46358691167; focused job 141648660756)
completed SUCCESS, all twelve exact yields and aggregate
positive_exact_yield, positive_grammar_language audited.
Only standard axioms [propext, Classical.choice, Quot.sound]
or subsets. Q and Surplus strong induction fixes succeeded;
F, S23, S23Sound, Exact all built.
CI #331 (46359142633; focused job 141650075068)
completed SUCCESS, both positive_S45_frame_identity and
positive_T_frame_identity verified and axiom-audited,
also reconfirmed complete negative theorem and all yields.
Full build job of #331 still running at last check.
New candidates pending CI:
- WeakFCPPositiveUFrame (f78ef78): U singleton frame
  equality via first-e, last-percent cuts in L5 and
  synchronized exponent decrement, no finite testing.
- Distribution.NonemptyRefinement (83b15f1): generic
  strong frame preservation on deleting epsilon and
  intersecting with nonempty words; weak counterpart
  under frame stability; criterion for stability and
  nonnullable case.
- Positive audit (450ce3a): six new axiom checks.
Two of twelve frame/closure identities verified, third
(U) candidate authored. All twelve yields verified.
No new project axioms/placeholder proofs authored.
No main/TeX change or PR merge. Next: CI diagnostics for
UFrame and NonemptyRefinement; H/E/C/J/Q/F strong
identities, S1/S2/S3 weak identities including nullable
context claim, coarse product refinement and final
positive theorem; Algorithm 3 outstanding.

## 09 phase 56 (2026-11-30 JST)

Resumed at 38db775. Main ecee7cb is separate reverse-gap
R1+ exploration, not modified here.
CI #327 (46358691167) both jobs SUCCESS, full library
green at 0bf807b0b3bab72a9a32f5d446d2323058aea797,
including all twelve exact yields. Negative theorem remains
unconditionally verified. #334 (46359938841, focused job
141652596095) built Distribution.NonemptyRefinement, but
UFrame failed with three nil-append normalization errors
(lines 29,40,75). Repaired in b1415d6; #335 (46387838597)
pending. Individual axiom prints for the generic refinement
lemmas and U still pending aggregate success.

New candidate proofs pending CI:
- WeakFCPPositiveBlockCuts (cdb1ddd, e91b574): isolates L2/L3
  by final c/d/e, excludes mirrors and percent branches;
  exact first-hash and protected middle cut removes V/V0
  around the c/d/e blocks. Specializes to a# and b#,
  selecting the required count inequality branch.
- WeakFCPPositiveBlockFrames (4de8c7b): four exact strong
  frame identities H,E,C,J, using exponent restrictions
  forced by the supplied terminal prefix and suffix.
- Positive audit expanded by eight checks (5f352da).
Two of twelve frame identities verified (T,S45); five
additional candidate identities U,H,E,C,J authored.
Remaining Q,F strong, S1,S2,S3 weak and nullable-context
claim, coarse product refinement, Algorithm 3.
No new project axioms or placeholder proofs authored.
No changes to main/manuscript or merge of PR #186.
Next: collect #335 and newer focused CI, fix diagnostics
on BlockCuts/BlockFrames and prove Q/F frame identities.

## 09 phase 57 (2026-11-30 JST)

Resumed at f0811bf. Main 9763fce refreshed 09 PDFs;
no main or manuscript change by this phase.
CI #335 (46387838597, focused 141742550025, full build
141742550455) both jobs SUCCESS. New full-green baseline
b1415d6f3b62b19b4e55024e95967b78ae5511cd.
U frame identity and all four NonemptyRefinement lemmas
axiom-audited: standard axioms only (weak_frame_nonemptyPart
axiom-free). All twelve exact yields and negative direction
remain verified. Three of twelve frame identities verified.
#340 (46388314708 focused 141744128594) reported only
two BlockCuts prefix normalization errors at 103,124;
fixed via definitional equality (29c41cd); #341
(46391426444) pending. BlockFrames not yet tested.

New candidate proofs (pending CI):
- WeakFCPPositiveBinaryFrames (1b87f31,c0d923f): exact
  cd suffix test for first-block GE, and sde suffix test
  for first-block LE with s in {a,b,hash}; excludes
  incorrect branch via protected final cuts, recovers V
  prefix and count inequality; first-block extraction
  at hash or binary-only prefix.
- WeakFCPPositiveQFFrames (3176586): exact Q and F
  two-frame identities. Q excludes interior hash by
  opposite inequalities after extra leading a, F forces
  interior hash by extra trailing a; both require
  equality of counts of the first block.
- Positive audit expanded (2ea9ae1) by eight checks.
All nine strong identities now have proof scripts:
T,U,S45 verified, H,E,C,J,Q,F pending CI.
Remaining S1,S2,S3 weak identities, nullable-context
claim, coarse product refinement, Algorithm 3.
No new project axioms or placeholder proofs authored,
no merge of PR #186.
Next: collect #341/newer CI, repair block/binary/QF
proofs, then weak frame closure identities.

## 09 phase 58 (2026-11-30 JST)

Resumed at 421ef46. Main unchanged at 9763fce.
#346 (46391920230, focused job 141756210607) compiled
BlockCuts, all twelve yields, UFrame and PercentFrames.
BlockFrames only errors: C constructor/binder collision in
positive_C_frame_identity, fixed with explicit ctx binder
(7d4d74d). BinaryFrames five literal suffix normalization
errors, fixed using cons_append/nil_append (477edc2).
#348 (46396265639) pending at last check.
Full-green baseline remains #335 b1415d6.

New candidates pending CI:
- WeakFCPPositiveWeakFrames (97e66d8,01c52b4): exact
  S2/S3 exemplar pair identities L2 union J0 and L3 union
  J0, via opposite binary completion branch exclusion
  and c/d/e count comparison. Weak closure upper inclusions
  (e987ed1). Lower inclusions still require arbitrary
  context shape/nullable claim.
- WeakFCPPositiveMirrorFrames (660d703): singleton @
  forces every S1 frame to have mirror pair shape, yielding
  J0 subset closure S1 and union lower inclusion.
  Shared J0_context_stable for any V/V0 context.
- Audit additions (9f9104c,5b7a5b0,e81f5e7).
Three of twelve frame identities verified; six strong
candidates pending; S2/S3 exemplar identities and upper
inclusions authored; S1 lower inclusion authored.
No new project axioms or placeholder proofs authored,
no manuscript/main change or PR merge.
Next: CI repairs, S1 exemplar upper inclusion via same
binary completion cases, S2/S3 arbitrary-context shape
(in particular percent exclusion for all e exponents),
then closure identities, nullable claim, coarse product
refinement and Algorithm 3.

## 09 phase 59 (2026-11-30 JST)

Resumed at d2a60b4. Main 6dff739 refreshed 09 PDFs;
no main/manuscript change by this phase.
#348 (46396265639 focused job 141770945097) compiled
WeakFCPPositiveBinaryFrames, including cd/de suffix tests
and first-block extraction. BlockFrames parse errors from
typed bounded quantifier fixed (eda3067); QFFrames
literal suffix normalization and empty HashTail substitution
fixed (b39d265). #355 (46396858062) negative audits passed,
positive audit in progress at last check.
Full-green baseline remains #335 b1415d6. Three exact
strong frame identities verified; remaining six pending.

New candidate proofs (not CI verified):
- WeakFCPPositiveNullableCuts (5ca0eed,9375d56):
  protected last-hash prefix cut, run cuts, L23 and L5
  decomposition of p # c d^n e^t a q. L5 forces n=1
  and t != k where q=z c^k % f^l.
- WeakFCPPositiveNullableClaim (4b8dac7): manuscript
  Claim for nonempty L2/L3 contexts, using t=q.count c
  for L2, n=t=2 for L3. Derive V/V0 context shape,
  frame stability under epsilon deletion, lower closure
  inclusions, exact weak S2/S3 closure identities.
- WeakFCPPositiveMirrorFrames (4185217): mirror prefix
  stripping, same-letter completion branch split, two
  frame exemplar equality for S1 and exact closure identity.
- Positive audit expanded (b3f4b01,bfc5380) by fourteen checks.
All twelve frame/closure identities now have proof scripts,
three verified and nine pending; all twelve yields already
verified. Nullable-context Claim authored, pending CI.
No new project axioms or placeholder proofs authored.
No main/TeX changes or merge of PR #186.
Next: collect newer focused CI, repair remaining
BlockFrames/QF/WeakFrames/MirrorFrames/NullableCuts/Claim
errors, assemble typed coarse product grammar, final
nonmonotonicity theorem and Algorithm 3.

## 09 phase 60 (2026-11-30 JST)

Resumed at 3312fe3. Main 0863d6c is separate independent
review prompt, not modified here.
#355 (46396858062) compiled WeakFrames and the phase-58
MirrorFrames lower inclusion, but had old Block/QF errors.
#356 (46397452351, focused 141774974983, full 141774974728)
both jobs SUCCESS. New full-green baseline b39d265.
All nine strong frame identities (Q,F,H,E,C,J,T,U,S45)
and S2/S3 exemplar equalities, upper inclusions, S1
mirror context shape and lower inclusion axiom-audited.
Standard axioms only; negative theorem and all yields
remain verified.
#359 (46397836224) had four NullableCuts normalization
errors, #361 (46398035026) one MirrorFrames error.
Repaired mirrorRight simplification (e88b9d1) and
run-cut/length normalization (82f4216), #363
(46403266936) pending.

New candidate WeakFCPPositiveTyped (fab8345):
coarse fresh-identity observation on Option Unit and
factor from indicatorObservation; all twelve nonempty
closure identities; productive allowed pair predicate
coarseOK (excludes empty-yield pairs instead of trimming
after construction); use existing allowedRules/yield/
language/finite/typed results. Identity fibre uses empty
frame set, nonempty fibre uses original <=2 frames.
Candidate weakFCP_coarse_typed and weakFCP_nonmonotone
assemble exact manuscript positive and negative halves.
Five audit checks added (ac0cfb4).
No new project axioms or placeholder proofs authored.
No manuscript/main changes or PR merge. Final candidate
not CI verified; remaining weak identities and nullable
Claim pending. Next collect #363/latest focused CI,
repair and audit final theorem, check exact statement
against current manuscript, then Algorithm 3.

## 09 phase 61 (2026-11-30 JST)

Resumed at bb3813d; main 1a202bc, manuscript blob
526be234995632711e202c9bfdd5114926e0b2a4 checked against
prop:weak-not-preserved. Full-green baseline remains
#356 b39d265 (nine strong identities, all yields,
negative theorem and intermediate weak inclusions).
#366 (46403540818, focused 141795883481, full
141795883070) failed at one MirrorFrames normalization
error: simp had already stripped the two leading letters.
Fixed by using the resulting tail equality directly
(a650f87). NullableCuts now imports WeakFrames rather than
MirrorFrames (8bcb90c); NullableClaim imports both
(55a1ee4), allowing independent checks of the cut lemmas.
#367 46408435575 and #368 46408521731 still running at
last observation.

Current manuscript (a) includes untyped weak FCP as well
as coarse typed membership, and the corollary asserts
class noninclusion for each k>=2. Added candidate
strong_exemplars_closed, positive_all_closure_identity,
weakFCP_untyped, weakFCP_coarse_typed_of_ge_two,
weakFCP_nonmonotone_full (4fb104c); audit added all
five (f1db992). These are not yet CI verified.
No claim made for k=1 class noninclusion.
No new project axioms or placeholder proofs authored,
no manuscript/main change or merge of PR #186.
Next: recover CI #367/#368/newer, repair NullableCuts,
NullableClaim, Typed as needed; final audit of both
untyped and typed endpoints and explicit noninclusion.
Algorithm 3 not started.

## 09 phase 62 (2026-11-30 JST)

Resumed at ad4478c. CI #367 (46408435575; focused
141812728961) and #368 (46408521731; focused
141813025275) both compiled WeakFCPPositiveMirrorFrames
(including S1 exact weak closure) and NullableCuts.
Only reported error in each focused positive job:
NullableClaim count c (replicate l f)=0, at line 50/51.
Repaired explicitly with existing pow_count_other c f
(by decide) l (0e45eb1). #372 (46409332538) in progress
at last check. All remaining typed assembly checks
blocked by that one prior error; not yet verified.
Full-green baseline #356 b39d265, nine strong frame
identities axiom-audited; S1 weak closure now compiled
but not independently axiom-audited. S2/S3 candidate
closure identities and nullable-context Claim pending.

New Paper09.WeakFCPPositiveClosureAudit (4d10803):
18 declaration-level axiom checks including nine strong,
three weak, both nullable shapes, both frame stability
equalities, all yields and grammar equality. Focused CI
now runs this independently before aggregate typed
audit (9014b1d). This isolates the closure results from
any later typed-assembly errors.

No new project axioms or placeholder proofs authored,
no manuscript/main changes or merge of PR #186.
Next: collect #372 and newer focused CI, verify Claim
and all 12 closures, address actual Typed diagnostics,
audit weakFCP_nonmonotone_full; then Algorithm 3.

## 09 phase 63 (2026-11-30 JST)

Resumed at d4da80d. Main 5055586 is separate full review;
09 TeX blob 526be234995632711e202c9bfdd5114926e0b2a4 unchanged.
CI #373 (46409502332, focused 141816401504):
independent closure audit SUCCESS, all 18 declarations
axiom-audited, standard [propext, Classical.choice, Quot.sound].
All twelve exact yield equalities and all twelve frame/
closure identities now verified. In particular S1/S2/S3
weak closure identities, both nonempty-context shape
theorems and both frame-stability equalities verified.
Negative audit also passed. Aggregate positive audit failed
only at WeakFCPPositiveTyped.lean:109 redundant rw [hs]:
cases already substituted the second component. Removed
that rewrite (7da026a), CI #375 (46417780282) running.
No other Typed error reported in #373; do not infer final
success until actual fresh audit logs. Full-green baseline
remains #356 b39d265 pending #375.

Reopened current main.tex; prop:weak-not-preserved matches
candidate weakFCP_nonmonotone_full, including untyped,
coarse membership, universal negative and class
noninclusion for k>=2. Algorithm 3 passage at lines
1142-1156 remains unformalized; no claim for k=1.
No new proof assumptions, placeholder tactics, manuscript/
main edits or PR merge. Next: obtain #375 exact axiom lists
for final declarations and full build; then start Algorithm
3 extension from the cited primary source, not just a
conditional restatement of the manuscript paragraph.

## 09 phase 64 (2026-11-30 JST)

CI #375 (46417780282, focused 141844777293) SUCCESS.
Actual axiom print of weakFCP_nonmonotone_full, weakFCP_untyped,
weakFCP_coarse_typed, weakFCP_not_typed and weakFCP_nonmonotone:
[propext, Classical.choice, Quot.sound]. coarseRefinement
only [propext]. All twelve yields and frame/closure identities,
both nullable-context claims, positive and negative halves and
explicit class noninclusion for every k>=2 now kernel-verified.
prop:weak-not-preserved COMPLETE at 7da026a in focused audit.
Full build #375 status reported separately, not inferred.
No extra project axioms or sorryAx in final theorem.
Main 0c70231, TeX blob 929d3b13b423027174d919222b6bc1c9dfb2c128:
Algorithm 3 paragraph now explicitly names two short atom-cover
words depending on the order of unaryOpen and binaryOpen.

Started remaining Algorithm 3 extension. Primary author manuscript:
https://makotokanazawa.ws.hosei.ac.jp/publications/wollic2023.pdf
(WoLLIC 2023, section 3.2, author pp.11-15, Algorithm 3,
Theorems 7-8, property d-dagger-prime). Checked text; web PDF
screenshots unavailable (cache miss). Q uses the test domain
Sigma<=s (E Sigma<=s)<=r, not E alone; P tests E-restricted
child yields; bounded terminal blocks need not occur in D.
New candidate modules, pending CI:
- ExtendedQueryRepresentatives (4e2ce49): bounded domain,
  quotient test and representative definition, monotonicity,
  representative existence by well-founded descent, exact
  quotient at stable Q with fixed J and full factor coverage.
  Full coverage at one finite stage is appropriate for finite
  M_n; general infinite-language convergence not proved.
- ExtendedStageRefutation (585166a): exact bounded block
  candidate and P rule predicate, stable-stage closedness,
  exponential local data bound given root/child expression
  labels and their exact denotations. Reuses cleanWord
  refutation; no observed terminal-block premise.
- ExtendedLearnerAudit (48f6771) 11 axiom checks; focused
  CI step (9dfcef0).
Remaining: full guarded-expression syntax/enumeration, actual
J recurrence and fixedness, finite-target factor exhaustion,
root/child atom availability via Q, complete stage/run bound,
small normalized atom-cover word and applicability of Thm 8/
d-dagger-prime. Not claiming Algorithm 3 verified yet.
No main/manuscript edits or PR merge.

## 09 phase 65 (2026-11-30 JST)

CI #375 (46417780282) both jobs SUCCESS, full job
141844776939, focused 141844777293, commit 7da026a.
Full library green including completed weak FCP
nonmonotonicity theorem and textual guard.
#379 (46419728732, focused 141851474875) compiled
ExtendedQueryRepresentatives; ExtendedStageRefutation
failed at parser token collision around unspaced <=s
(Unicode). Spaced the bounded comparisons (04904df);
fresh CI pending.

Reopened author manuscript WoLLIC 2023 PDF pp.8,11-13:
exact guard is atom; inter with guarded LEFT operand;
union with both guarded. Operations include zero-ary
empty, epsilon and letter constants. Atom uses zero
operation symbols. PDF text available, screenshot
requests failed (cache miss). New candidates:
- ExtendedExpressions (fe1255f): full extended regular
  expression syntax, denotation, operation-symbol count,
  allowed operation set, guarded labels, factor containment,
  exact stable atom availability from stable label set
  (not requiring stability of Q separately).
- ExtendedStableAtoms (9a0713b): finite monotone sample
  exhaustion, finite-target factor coverage of bounded
  test domain; fixed-reset stable expression-stage data
  lower bound using existing root_context_of_sample,
  stable_atom_exact, guarded factor containment and local
  refutation. No explicit premise of availability of
  desired root/child denotation in the statement.
- ExtendedLearnerAudit expanded by seven checks (765c206).
All new candidates pending CI. Remaining actual run
recurrence and fixed J/nonempty reset proof, finite
target instance, exact initial atom and reset coverage,
convergence/applicability, normalized atom-cover short
word and d-dagger-prime conclusion. No claim of full
Algorithm 3 verification. No main/manuscript edits,
new project axioms or placeholder proofs, no PR merge.

## 09 phase 66 (2026-11-30 JST)

#384 full existing library build SUCCESS; focused new Algorithm 3 audit
failed in ExtendedExpressions (implicit subset arguments in union) and
ExtendedStageRefutation (universe mismatch with dualBinary_realizes).
Repairs 2e87cbe and 0dcd7f0, pending CI. QueryRepresentatives compiled.
Reopened author PDF Algorithm 3 p13 and Theorem 7, exact J reset recurrence.
Screenshot cache miss; text available. ExtendedRun (46cb391) implements
first-datum-indexed reset, fixed initial atom, stage grammar and three
reset invariants (subsample, nonempty, fixed under coverage). Audit extended.
Candidate only: actual stable-stage coverage must still be derived from
reset grammar coverage, then connect to stable atom lower bound. Need
prove literal/segmented reset coverage for bounded terminal blocks;
finite target instance and short normalized atom-cover datum remain.
No manuscript/main edits or PR merge. No new axioms or placeholder proofs.

## 09 phase 67 (2026-11-30 JST)

Resumed a82d75d. #388 (46425931953, focused 141872747689)
compiled ExtendedQueryRepresentatives and ExtendedExpressions;
existing full build SUCCESS. Remaining StageRefutation error:
implicit word argument in closed_iff_rules, fixed 1f4bea4.
Rechecked Kanazawa 2023 pp.12-15 (PDF text, p13 screenshot
cache miss). Important: reset coverage of all data is not
guaranteed for arbitrary bounded-block grammar. Rather than
assume reset coverage, use monotonicity of reset samples
and J, hence retain a context yielding the desired quotient
at every later stage. At full factor coverage and stable
nonterminal set, the corresponding exact atom occurs at i.
ExtendedRun now defines actual stage rules/labels and
ExtendedStabilizes, reset/context monotonicity, and the
candidate extended_run_data_bound (023fc3b). This avoids
assuming fixed J, correctness of stable grammar, or desired
atom existence. Restricted run alphabet to Type (universe
zero) to match existing stage-refutation interface.
Explicit fullWords recursion over unary/binary root choices,
fullWords_spec, deletedWords_finite and
extended_run_data_bound_finite (67db273): removes finiteness
premise from the concrete run theorem. Audit six new checks
(4449f27). All new proof scripts pending CI.
#389 46429581205 pending. Remaining: compile/audit actual
run theorem, short datum covering normalized atoms and
applicability of Theorem 8 and d-dagger-prime. No claim
of unconditional convergence or full Algorithm 3 verification.
No manuscript/main changes, no new project axioms or placeholders,
no PR merge.

## 09 phase 68 (2026-11-30 JST)

Resumed 74c2889. #392 (46430023978 focused 141886995881)
compiled ExtendedQueryRepresentatives, ExtendedExpressions,
ExtendedStageRefutation (including local exponential bound).
Only reported failure in ExtendedStableAtoms line 41 Finset
membership coercion, repaired d5f1009. #394 46434215182 pending.
Existing full library job #392 succeeded, not the new focused audit.
Main 2d58e04, TeX blob 2204a7609a9ad6956ffd6718b1c0a94713041612:
Algorithm 3 paragraph unchanged in relevant claim. Reopened
Kanazawa 2023 author PDF pp.11-13; exact pair order is lexicographic
in the two length-lex ordered components; screenshot p13 cache miss.
Reused verified words/mem_words_iff from BracketedEnumeration,
removed duplicate enumeration in ExtendedRun (55d18f9,2872e4a).
New ExtendedMarkedPresentation (51b8584) candidate: allExpr
as complement of empty, hasUnaryExpr as all·unaryOpen·all,
markedExpr with <=8 operation symbols (unmarked category uses
quotient alone), guardedness, equality to verified untyped kernel
closure, SPP by reuse of markedGrammar_untyped_kernel_spp.
Short raw atom-cover datum unaryWord n of length 2n+1 <= (n+1)^2,
all unaryFrame contexts occur. This is NOT yet the normalized
atom cover under the author's pair order. Need both alphabet-order
cases, including binary left spine and proof of globally first
quotient representatives. Audit seven new checks d3a8070.
All new candidates pending CI. Remaining actual run verification,
normalization, Theorem 8 applicability and d-dagger-prime length
consequence. No new project axioms/placeholders, main/manuscript
edits or PR merge.

## 09 phase 69 (2026-11-30 JST)

Resumed 3d977dd. #397 (46434622715, focused 141903163252)
compiled ExtendedQueryRepresentatives, ExtendedExpressions,
ExtendedStageRefutation and ExtendedStableAtoms (fixed-reset
stable atom stage bound). Existing library build SUCCESS.
ExtendedMarkedPresentation had wordProduct witness order,
Bool false branch simplification and Nat.add_assoc errors;
repaired 7737967. ExtendedRun had let-bound N membership
cast error; repaired 3a8b5c5. #399 46439028790 pending.
Current TeX blob 2204a7609a9ad6956ffd6718b1c0a94713041612
Algorithm 3 paragraph rechecked; unchanged relevant claims.

New ExtendedNormalizedAtoms (b7a7478,37d4381,d7c9359):
- minimum tree word length uniquely attained by unaryWord;
  TreeSlot prefix length lower bound n-i; equality implies
  only opening letters. Uniform unary prefix fixes suffix;
  uniform binary prefix forces minimum suffix from shortest
  unary siblings, equality gives exact suffix.
- exact_quotient_slot from cleanWord i and verified locate_slot.
- shortSpineWord (binary left spine with unary right siblings),
  exact length (n+1)^2, membership M_n for n>=2,
  shortBinaryFrame occurrences for every MarkNT;
  exact quotient fullLanguage i for i<n, n>=2.
- explicit length-first word order and lexicographic pair order;
  unaryFrame_normal_min and binaryFrame_normal_min for the
  respective order of opening letters. Minimality excludes
  any smaller context with same fullLanguage i quotient.
  Root quotient M_n separately needs trivial empty context.
  Need integrate normalized atom labels, prove equivalence to
  canonical representative under strict total well-founded order,
  allowed op/rank checks, and Theorem 8/d-dagger-prime bridge.
New 13 axiom audit checks c69b671; all new scripts pending CI.
No new project axioms/placeholders or main/manuscript edits.

## 09 phase 70 (2026-11-30 JST)

Resumed d9096f9. Focused #399 (46439028790, job
141918720827) SUCCESS. Actual audit logs confirm
extended_run_data_bound, extended_run_data_bound_finite,
markedExpr_spp, markedExpr_count and unary_atom_cover
with standard axioms only. All 31 prior extended learner
audit declarations compiled. Full job still running at last
check. This verifies the actual-run exponential lower bound
conditional on stabilization, and raw eight-operation SPP.
#403 (46439578147, job 141920679704) compiled all prior
modules but failed in ExtendedNormalizedAtoms: missing
DualRootContexts import, list nil append normalization,
implicit context in singleton membership, indentation in
lambda tactics, and rewriting hd in wrong hypothesis.
Repairs 0e008d6. Structural length-minimum and suffix
uniqueness proofs had no reported errors, not yet axiom-audited.
New ExtendedNormalizedSPP (5d714b6) combines both alphabet
orders, exact quotient of normalized frames (including root),
global minimality, normalized expression guard and operation
bound, SPP equality, short single positive datum and all
expression labels using explicitly allowed operations.
normalized_expression_presentation is candidate final
short normalized atom-cover theorem. Added nine audit checks
f489237. All new normalization proof scripts pending CI.
Remaining: repair/audit new modules, ensure order is strict total
well-founded as required by source, establish applicability
of source Theorem 8 (including all its actual hypotheses)
and d-dagger-prime length consequence. Do not claim theorem
of convergence proved by conditional run bound.
No main/manuscript edits, new project axioms or placeholders,
no PR merge.

## 09 phase 71 (2026-11-30 JST)

Resumed d901590. #399 (46439028790) both jobs SUCCESS,
including full build 141918721772 and focused 141918720827.
#407 (46441228628, focused 141926484209) compiled
ExtendedNormalizedAtoms (including both global minimality
lemmas), plus all previous core modules. Full existing build
141926484737 SUCCESS; focused aggregate audit failed only
at ExtendedNormalizedSPP line 41, root quotient equality.
Repaired with empty_root_quotient (89bb65c); #409
46447015771 running. No new normalization axiom audit
claimed until fresh successful logs.

Reopened Kanazawa 2023 author PDF pp.8,13-15, including
Theorems 7 and 8 and nested quantifiers of d-dagger-prime.
Screenshot attempts pp.14-15 cache miss. Text checked.
New ExtendedFiniteConvergence (94aa69f): for a finite
target the monotone exhaustive sample is eventually the
full finite language, and after at most one further step
reset sample is constant; hence actual run labels/rules
stabilize. This is not correctness of the resulting grammar.
Also extended_run_additional_long removes initial singleton
from the necessary long datum given strict length separation.
New ExtendedTheorem8Interface (7fa1104): explicit bounded
blocks (r>=2,s>=1), sourceMarkedExpr with literal empty-context
start atom, denotation and SPP preservation; package
extended_theorem8_hypotheses including exact target,
short normalized atom cover, operation set and bound.
Nine new axiom checks 4ead8cb. All new code pending CI.
Remaining: audit all new modules, strict total/well-founded
pair-order instantiation (or explicit hypotheses),
actual stable grammar correctness in finite case or invoke
published Theorem 8 as a cited external theorem, numeric
strict separation for n>=4 (height n+1) and final combined
long additional data statement. No theorem for cardinality
bound of d-dagger-prime asserted; its nested choices are
external source result. No manuscript/main changes, no
project axioms or placeholders, no PR merge.

## 09 phase 72 (2026-12-01 JST)

Resumed 4462c62. #412 (46447570135 focused 141948973964)
compiled all previously verified core modules and
ExtendedNormalizedAtoms; failed only in ExtendedNormalizedSPP
root quotient branch, since empty_root_quotient is not imported.
Repaired directly using deletedLanguage_root_frame (d7fd62e,
then simpler f4a452e). #409 and #412 existing library jobs
SUCCESS; neither confirms new aggregate audit.
Decoupled ExtendedFiniteConvergence from normalization dependency
(e4d6128); explicit import in Theorem8Interface (f9afb9e).
New ExtendedAdditionalData (231e8e9), conditional on well-founded
pair order: numeric separation (n+2)^2 < 3*2^n-2 for n>=4,
normalized short start with SPP and globally minimal atoms,
existence of stable stage for every exhaustive monotone finite
sample starting at singleton d, long noninitial datum at every
stable stage. Additional pool bound when all post-initial examples
at a stable stage belong to that pool. Three new audit declarations
ba0680a. Independent NormalizationAudit and FiniteRunAudit
(e28e682,32708f9), workflow ffe1a69, so CI can isolate errors.
Reopened Kanazawa 2023 author PDF p14-15 (Theorem 8 and
d-dagger-prime nested quantifiers). Screenshots cache miss; text
available. Distinguish stable grammar correctness and source
cardinality guarantee from our length bound: neither is yet proved
by finite stabilization alone. Explicit order instantiation and
precise link from source's sufficient data to stable stage remain.
All phase 72 additions pending CI; prioritize actual diagnostics,
not new speculative modules. No new project axioms or sorry,
no manuscript/main changes or PR merge.

## 09 phase 73 (2026-12-01 JST)

Resumed b469694. CI #419 (46454807208, focused
141974750269) independent NormalizationAudit SUCCESS and
FiniteRunAudit SUCCESS. Actual axiom logs confirm both
unaryFrame_normal_min and binaryFrame_normal_min,
shortSpineWord_length, shortBinaryFrame_quotient,
normalized_expression_presentation, extended_finite_run_stabilizes,
extended_deleted_run_stabilizes and extended_run_additional_long
with standard Lean axioms only. Existing full build 141974751119
SUCCESS. ExtendedTheorem8Interface also compiled (not yet
independently axiom-audited). Aggregate failed only in
ExtendedAdditionalData: pow_succ rewrote the quadratic term
instead of the exponential in the numeric induction, and the
stabilization index i was omitted twice in theorem statement.
Repaired all three at 657f93a: rw [pow_succ 2 n], explicit i.
Fresh CI pending.

Source crosswalk checked in Kanazawa author PDF
https://makotokanazawa.ws.hosei.ac.jp/publications/wollic2023.pdf
pp.13-15: Thm 7 (correctness conditional on stabilization),
Thm 8 (convergence with guarded SPP of adequate operation
bound and bounded production rank/terminal blocks), and
(d-dagger-prime), whose additional data are nested D', t, D''.
For the singleton normalized initial datum d, choose a positive
presentation with these additional examples and no interspersed
ones up to the guaranteed stable stage, then extend to an
exhaustive presentation. The additional-pool length lemma
applies to D' union {t} union D''; it does not assert which
component contains the long word, or prove the source's
polynomial cardinality bound. Theorem 8 itself remains a
published external theorem, not a project axiom. Screenshot
requests for PDF pp.14-15 returned cache miss; text available.
The explicit source pair-order well-foundedness and formal
source data-efficiency quantifier bridge remain outside current
verified statements. Do not confuse finite stabilization with
correctness; Thm 7/8 provide the latter externally.

Next: collect fresh aggregate CI; if green, verify axiom lists
of extended_theorem8_hypotheses, extended_short_start_long_additional
and extended_additional_pool_bound. Then integrate final verified
module into Paper09.Audit and library root if appropriate, check
exact current TeX and document remaining source-level dependencies.
No new project axioms or placeholders, no manuscript/main changes,
no PR merge.

## 09 phase 74 (2026-12-01 JST)

Resumed 02b2064. CI #421 (46458608578, focused job
141988339092) SUCCESS for all three Algorithm 3 audits and
weak FCP audits. Actual logs include extended_theorem8_hypotheses,
quadratic_lt_exponential_data, extended_short_start_long_additional,
extended_additional_pool_bound and weakFCP_nonmonotone_full:
[propext, Classical.choice, Quot.sound]. No sorryAx in these
declarations. Aggregate ExtendedLearnerAudit prints 67
declaration axiom lines. Full job 141988338457 still running
at first check. The Algorithm 3 length-bound construction is now
kernel-verified, including finite stabilization, both normalized
atom covers and the bounded additional-pool result. Integrated
ExtendedLearnerAudit into Paper09.Audit (cbcb9e0), already
imported by KuriyamaMathlib.lean; fresh integration CI #423
46460035992 pending.

Current main 2d58e048d95b8d84658491e2ba285cb338d090b8,
09 TeX blob 2204a7609a9ad6956ffd6718b1c0a94713041612,
reopened exact Algorithm 3 paragraph. Verified crosswalk:
- root/child quotient and rule rejection: extended_run_data_bound_finite
  for the modeled Algorithm 3, assuming a well-founded context order
  and exhaustive monotone positive samples.
- short normalized SPP and explicit operation/rank/block bounds:
  normalized_expression_presentation, extended_theorem8_hypotheses.
- short/long separation: extended_short_start_long_additional,
  extended_additional_pool_bound. Lean uses height n+1; paper uses N=n+1.
  For N>=5, initial length <=(N+1)^2 and a noninitial
  word length >=3*2^(N-1)-2 at every stable stage.
- external dependencies: exact identification guarantee of
  published Theorems 7/8, source (d-dagger-prime) cardinality
  guarantee and transfer of its nested data choices to a stable
  stage, and concrete well-foundedness/strict totality of the
  source order are not kernel-proved by these statements.
  The length theorem assumes WellFounded (atomPairOrder lt).
  Do not claim full paper or full source algorithm correctness
  verified merely from the aggregate audit.

No new axioms, placeholder proofs, manuscript edits, main
updates or PR merge. Next collect integration CI and either
discharge the explicit order assumption and source-quantifier
bridge or record them as external dependencies in the
declaration-level manuscript coverage audit.

## 09 phase 75 (2026-12-01 JST)

Resumed 27ab518. #421 (46458608578) BOTH jobs SUCCESS.
#423 (46460035992), after importing ExtendedLearnerAudit
into Paper09.Audit and hence the library root, BOTH jobs
SUCCESS (build 141993420175, focused 141993419492).
All previously verified Algorithm 3 and weak FCP results
are now integrated with a successful full library build.

New ExtendedAtomOrder (6fb4b0c,1cf062e,98362d1) candidate:
rank each letter by the number of its strict predecessors,
strictly increasing under any irreflexive transitive letter
relation; rank <6 for the five-letter alphabet. Encode words
of equal length in radix 6, compare (length,code) by
well-founded Prod.Lex; compare the pair of words by a second
Prod.Lex. Prove shortlex and pair-order well-foundedness,
transitivity, trichotomy for total letter order, and select
the unary/binary normalization case. This would discharge
the explicit WellFounded (atomPairOrder lt) and case
premises in the verified final theorem. All new scripts
pending CI; no claim of proof success yet.
Independent nine-check ExtendedAtomOrderAudit a845171,
workflow step 5fd0b8c (after previously verified audit,
runs independently). First workflow edit matched wrong
existing step shape and was not applied; corrected using
actual workflow text. No new project axioms or sorry.
Source-order definitions reused from ExtendedNormalizedAtoms;
no new source claim. No manuscript/main changes or PR merge.
Next: actual order CI diagnostics, integrate once green;
precise sufficient-additional-data quantifier bridge and
current manuscript declaration-level coverage audit remain.

## 09 phase 76 (2026-12-01 JST)

Resumed f52384f. #428 (46463593479) and #429
(46463655212) still running; no new order CI diagnostics
available. #423 remains the verified integrated baseline.
New ExtendedOrderedConclusion (30f9711) connects the
candidate atomPairOrder_choose_case to previously verified
extended_short_start_long_additional. Its strict-order
wrapper quantifies over an arbitrary irreflexive, transitive,
total letter relation, without assuming context well-foundedness
or specifying which opening letter is earlier.
The second theorem extended_three_block_bound specializes
verified extended_additional_pool_bound to D' union {t}
union D'', with explicit stable-stage and no-interspersed-data
hypotheses. Two additional axiom checks in the independent
ExtendedAtomOrderAudit (e99ef53). All phase 76 scripts
pending CI, including phase 75 order proof dependency.

Reopened Kanazawa (2023) author manuscript
https://makotokanazawa.ws.hosei.ac.jp/publications/wollic2023.pdf
pp.14-15, Theorem 8 and (d-dagger-prime). Source guarantees
nested choices with polynomial cardinality bounds for D',
D'', and constant correct output after all chosen data arrive.
Our three-block theorem is only the implication from a
stable run with its prefix confined to the chosen blocks;
it does not establish the source's cardinality guarantee
or the existence of such a stable prefix independently.
Screenshot requests for pp.14-15 failed (cache miss);
text was available. No manuscript/main changes, new axioms
or placeholders, or PR merge.
Next: collect actual order CI diagnostics, repair as needed,
integrate the strict-order result only after successful audit;
final declaration-level coverage review still pending.

## 09 phase 77 (2026-12-01 JST)

Resumed 5f2fca7. #428/#431 focused failed only at
ExtendedAtomOrder.lean line 46, decide on a proposition
with free letter-order variable. Fixed by simp [atomWordCode]
(f588051). All previously integrated audits remain green;
new order theorem and wrapper still need fresh CI.
Reopened exact main commit 2d58e04, TeX 2204a760 and
inspected every labeled lemma/proposition/theorem/corollary
and fact, plus the Algorithm 3 paragraph. Coverage inventory
PAPER09_COVERAGE.md identifies two remaining proposition-level
gaps: prop:culminative and prop:one-kernel. The previous
completion of Algorithm 3 does NOT establish full paper coverage.
New Families.CulminativeMark (bc8d3b9): count unary nodes,
equivalence to literal unaryOpen count, zero-mark clean word,
minimum one-mark word length 3*2^n at height n+1 and witness.
Six-check audit 3250c2c, independent workflow de68913.
New proofs pending CI. Need remaining general exemplar/frame
lower bounds and J_n exact grammar/strong properties;
one-kernel short context proof via minimal derivation and
kernel substitution in both prefix and suffix.
No main/manuscript changes or merge, no project axioms or sorry.

## 09 phase 78 (2026-12-01 JST)

Resumed 76ca1bb. CI #435 (46466876774 focused 142017850077)
compiled ExtendedAtomOrder successfully. OrderedConclusion failed
only on malformed existential binder at line 22; repaired 273cfa0.
CulminativeMark failed only on cleanWord_length rewrite before
List.length_append simplification in unary branch; repaired 8a211c6.
Both repaired modules need new CI, order audit has not yet run to
completion. Reopened exact manuscript 2d58e04 TeX 2204a760,
prop:culminative(a,b).

New CFG.MinimumWordBounds (8d34344), candidate reusable lemmas:
costDerives_long_child finds a nonempty nonterminal child with
strictly smaller cost when yield length exceeds RHS length;
reachable_short_nonempty_node obtains a reachable nonempty node
of yield length <=rho by strong induction. finite_language_kernel_minimum
uses a nonempty initial kernel (finite empty closure is empty).
finite_language_frame_minimum uses a reachable short node, the
infinite fiber assumption for its nonempty yield, and injectivity of
context plugging to force a nonempty frame. New
Paper09.CulminativeLowerBounds (c81ef2d) specializes these to the
one-mark language, with typed kernel via existing reduction and
typed frame bound under infinite nonempty fibers. Eight additional
axiom checks 2e9193a. All new proofs pending CI; untyped frame
corollary via constant observer and exact J_n presentation remain,
as does prop:one-kernel. No new project axioms/placeholders,
no manuscript/main changes or PR merge.

## 09 phase 79 (2026-12-01 JST)

Resumed fc2b84c. #440 (46470482602) and #441
(46470565310) still running, no new order or culminative
diagnostics at last check. New Families.CulminativeCFG
(ad8277a): oneMarkRules on the existing 2n labels MarkNT,
unary child must have zero marks, binary mark counts add
exactly; grammar closure and converse indexed tree induction,
exact category yields (clean singleton or oneMarkLanguage),
initial language at height k+1. New CulminativeRuleCount
(ac20975): injective restriction of H_n rule codes, excluding
unaryMarked and binaryBoth; soundness, completeness,
exact enumeration of 4n-2 productions, RHS maximum 4
attained at height >=2. Eleven new axiom checks 166b5fd.
Latest #443 46471368134 queued. All new proofs pending CI.
Need strong singleton frame and kernel construction for J_n,
context length and exact maximum kernel length, untyped
frame lower bound, repair CI and update coverage. No
manuscript/main edits, no PR merge, no new project axioms
or sorry.

## 09 phase 80 (2026-12-01 JST)

Resumed b0bc991. #440 (46470482602 focused 142030674944)
context-order independent audit SUCCESS, including atomPairOrder_wf,
extended_short_start_long_additional_strict_order and
extended_three_block_bound (standard axioms only). CulminativeMark
and MinimumWordBounds compiled; CulminativeLowerBounds failed solely
at line 57, redundant omega after simp had closed goal. Removed
021b3ad. Integrated verified ExtendedAtomOrderAudit into Paper09.Audit
465e53a; full integration CI pending.
Reopened exact manuscript TeX 2204a760 prop:culminative.
New Families.CulminativePresentations 65ba766: clean binary
left-spine frame full-language quotient, zero outside mark count,
one-mark quotient P_i; outer unary wrapper gives clean singleton;
singleton kernel equality using fullLanguage_replace and mark-count
preservation; exact strong frame/kernel category equalities for J_n;
maximum kernel length 3*2^k attained, frame context length <=3*2^(k+1)-6
for height k+1>=2. Fifteen new checks 77b22db. New untyped frame
lower bound via constant Unit observer 35a3a46 and audit e24f787.
All new scripts pending CI. Need check phase 79 grammar/count CI,
fix new proof diagnostics, then bundle exact J_n presentation and
integrate only once green. prop:one-kernel still outstanding.
No project axioms or sorry, manuscript/main edits or PR merge.

## 09 phase 81 (2026-12-01 JST)

Resumed 371692a. #443 (46471368134 focused 142033776648)
failed in CulminativeCFG line 74 parsing count_label and
in older CulminativeLowerBounds redundant omega (already
removed in phase 80). Corrected count_label spacing and
separated arithmetic witness (05c1925). Compiler recovery
reported a downstream sorry warning in tree_mem_oneMarkRules;
no explicit sorry was inserted. Do not count as verified.
#448 still running when first checked.
Reopened exact manuscript 2204a760 prop:one-kernel, lines
968--992; new CFG.SingletonContextCompression (91f724c,
eca5fac,5d3f63a). ContextExpands L short original means
every context accepting short accepts original. Equivalent
to singleton closure membership; reflexive, transitive,
append-compatible. compress_rhs_singleton replaces whole
child yields by their kernels, with length <=rhs.length*max κ 1.
compress_prefix_spine follows last terminal of prefix in a
minimum-cost derivation, using AncestorHistory to bound path
length, weak word cut for exact boundary, SPP for compressed
category membership. Root singleton_prefix_compression and
singleton_prefix_separator package acceptance and rejection
preservation, length <=rho*|N|*max κ 1. Seven new independent
audit checks ccdf19a, workflow 46b0389. All candidate proofs
pending CI; suffix compression (symmetric or reversal),
two-sided separator, bounded context equality for arbitrary t,
finite frame family and typed corollary still outstanding.
No manuscript/main edits, merge, explicit sorry or project axioms.

## 09 phase 82 (2026-12-01 JST)

Resumed 9b01c56. #448 (46472115558 focused 142036472526)
compiled CulminativeMark, MinimumWordBounds and
CulminativeLowerBounds (all phase 80 lower bound statements);
failed only at the pre-phase-81 count_label parser error in
CulminativeCFG (already repaired 05c1925); compiler recovery
sorry warning was from that failed version. #454 (46472945467)
still queued at latest check. Lower bound independent audit
02daeb1 and workflow 59cead9 isolate those compiled statements
including new untyped frame corollary, pending axiom logs.

Reopened main 2d58e04 TeX 2204a760 prop:one-kernel. New
CFG.SingletonContextReversal (004b5db,789f463): reversal of
mixed rules and word sets; RHS realizations, least-closed
language, grammar language, singleton closure and SPP commute
with reversal; derive suffix compression from prefix compression.
New CFG.SingletonShortFrames (1b7471c,dc1274b):
two-sided separator, boundedSingletonFrames, exact equality
singleton_short_frames_eq for arbitrary word t (including
nonoccurring words), finite frame set via image of finite
language times bounded cut positions, untyped and typed
SPP transfer, integer parameter bound including a=0.
Twelve additional axiom checks 6ceb6fb. All new scripts
pending CI; no claim of formal completion until green.
Next: actual diagnostics, repair and integrate both propositions
when audited; final exact statement review remains.
No explicit sorry, project axioms, main/manuscript edits or merge.

## 09 phase 83 (2026-12-01 JST)

Resumed 1dade0a. #454 (46472945467) still in earlier audit
steps; #460 (46473879454) queued at first check. No fresh
culminative or singleton-compression diagnostic available
during this phase. Reviewed current CulminativeCFG,
CulminativeRuleCount, CulminativePresentations,
SingletonContextCompression, SingletonContextReversal
interface, SingletonShortFrames and shared ancestor/least
semantics. No new mathematical claims or verified theorem
status asserted. Two targeted proof robustness edits:
explicit Bool.false_eq_true in the clean kernel length
case (28477fd), use the already verified ancestor-history
insert-cardinality proof pattern (66a9c48).
Added independent CulminativeGrammarAudit (d9c90cf,
six checks) and SingletonPrefixAudit (3d90113, seven checks).
Workflow bad82de runs remaining proposition audits directly
after dependency/cache setup, before repeated older audits.
Retains all earlier checks and full build, and allows
independent checks after a failure. This is a CI ordering
decision, not a proof completion. Next: retrieve actual
#454/#460 or newer focused diagnostics, repair, then
integrate only successful modules. No new project axioms,
explicit sorry, manuscript/main changes or PR merge.

## 09 phase 84 (2026-12-01 JST)

Resumed 18ea15c. #454 (46472945467, focused 142039391438)
completed with failures in remaining proposition audits.
Actual logs confirm CulminativeMark, CulminativeCFG (all
exact category yields and initial language), MinimumWordBounds,
CulminativeLowerBounds compiled. Not yet successful independent
axiom audits. Four diagnostics:
- CulminativeRuleCount line 96 embedding application in
  Finset.mem_map equality not syntactically decodeOneMarkRule:
  expose via change, then rewrite (6ca8802).
- CulminativePresentations line 114 rewrite of clean singleton
  changed both sides of subset: use calc, rewriting target only
  (045d036).
- CulminativePresentations line 168 Bool false conditional:
  already fixed 28477fd in phase 83.
- SingletonContextCompression line 204 root minimum-cost
  premise: explicit NodeCost with simplified word then pass
  to minimum_node_cost (74ebd19). No error reported in preceding
  prefix-spine induction; not yet compiled as a module.
All reported #454 issues addressed. Reopened exact manuscript
TeX 2204a760 both propositions; no change to mathematical
statements or parameter bounds. #460 in earlier audit steps,
#464 queued at last check. New repair CI pending. Coverage
inventory updated to distinguish successful compilation from
axiom checks. No new mathematical declarations, explicit sorry,
project axioms, manuscript/main edits or merge.
Next: retrieve fresh diagnostics, especially reversal and final
short-frame equality, and integrate only independently audited
modules.

## 09 phase 85 (2026-12-01 JST)

Resumed 8d55049. #460 (46473879454) remains in earlier
audits; #464 (46474753810 focused 142045796274) reached
independent culminative lower-bound audit, still running;
#467 (46476211651) queued at last check. No fresh completed
diagnostic or axiom result for the remaining two propositions.
Reviewed exact reversal source and shared closure/SPP definitions.
Separated eight reversal semantics declarations into
CFG.ReversalSemantics (483dd9d), depending only on LeastSemantics;
SingletonContextReversal now imports it and the prefix module
(2e2c2b8). Added explicit reverseWordSet membership in start
soundness proof; unchanged mathematical statements.
Independent ReversalSemanticsAudit (ea94606) and workflow
4d915bc allow CI to check reversal even if prefix compression
fails; all previous checks retained. New audit not yet verified.
No new mathematical claims, project axioms, explicit sorry,
manuscript/main edits or merge. Do not report additional
verified results until actual CI logs available.

## 09 phase 86 (2026-12-01 JST)

Resumed 39416a0. #460/#464/#467/#471 full build jobs
SUCCESS (prior integrated baseline). #467 focused success
for culminative lower, grammar, complete presentation,
and singleton prefix audits. #471 (46476962207, focused
142053596995) additionally reversal semantics audit SUCCESS.
Parsed multiline axiom output for five independent audits
(CulminativeLowerAudit, CulminativeGrammarAudit,
CulminativeMarkAudit, ReversalSemanticsAudit,
SingletonPrefixAudit): 71 printed axiom-dependency entries
including duplicates; all standard propext, Classical.choice,
Quot.sound only, no sorryAx. Suffix compression module
SingletonContextReversal also compiled. Final
SingletonShortFrames failed at line 27 (omega did not
reduce pair projections) and line 119 (unspaced max syntax,
unknown identifier ax). Repaired both, explicit projection
change and spaced arithmetic/max plus positive bound
(e35d0cb). No mathematical statement changes.
Integrated independently verified CulminativeMarkAudit,
ReversalSemanticsAudit, SingletonPrefixAudit into Paper09.Audit
(071c6b7). Full integration and final short-frame audit
pending; did NOT import unverified SingletonCompressionAudit.
Coverage table updated, no manuscript/main edits or merge,
no explicit sorry or project axioms. Next: check repaired
final audit, integrate if successful, check full build and
complete exact manuscript statement-level review.

## 09 phase 87 (2026-12-01 JST)

Resumed 3b9d5c0. #473 (46482458915) and #474
(46482546241) BOTH jobs SUCCESS. #474 focused job
142073431971: SingletonCompressionAudit all 19 printed
dependency entries standard propext, Classical.choice,
Quot.sound only, no sorryAx. Full build includes phase 86
culminative, reversal and prefix imports. Final verified
SingletonCompressionAudit imported into Paper09.Audit
(fe3aa4c); new root integration CI pending.
Reopened exact main TeX blob 2204a760, checked the two
propositions, fact:ky, prop:learners and cor:primal-data.
Important correction to coverage: current bootstrap
PrimalConvergence.lean has old integrated coefficient
(2*r+1), not the exact sharp inequality claimed in
coverage. Attempt to fetch refs/pull/187/head returned 404;
no claim of verification of that separate branch in this
phase. Reused verified primalStage_rhs_length (d+r), kernel
label cardinality, typed deletion lower bound and soundness
in new Learning.PrimalSharpConvergence (f239fe7,617edbe):
sharp candidate stage and full-run inequality
(d+r)*d^(2*k+1) >= 3*2^n-n-5, plus polynomial comparison
to (r+1)*d^(2*k+2). Three new axiom checks
PrimalSharpAudit (1d364ed), independent workflow 05989a1.
All sharp scripts pending CI; real root form remains.
Coverage corrected. Exact source external identification
theorems and source-level Algorithm 3 cardinality guarantee
not formalized; prior external PDF claims not reverified.
No manuscript/main changes, merge, new project axioms
or explicit sorry. Next: check final root integration and
sharp audit, package real-root corollary and review remaining
manuscript hypotheses.

## 09 phase 88 (2026-12-01 JST)

Resumed 74a1614. #475 (46563582401), #478
(46563786903), #480 (46563860316) both jobs SUCCESS.
Final singleton compression root integration verified.
#480 focused job 142357803682: primal_candidate_stage_sharp_bound,
primal_convergence_sharp_bound, primal_sharp_polynomial_bound
all audited; standard axioms only, no sorryAx. Integrated
PrimalSharpAudit into root (b68de94), new root integration pending.
Reopened main snapshot 2d58e04 cor:primal-data: exact second
inequality is a real root. Added Learning.PrimalRealRoot
(8ce871c), with deletion_bound_positive, primal_real_root_of_sharp
and primal_convergence_real_root, using Mathlib rpow monotonicity
and arithmetic. Independent audit ce9574d, workflow bd3f448.
New real-root scripts not yet compiled. No claim of exact
manuscript-wide coverage or verification of external KY/Algorithm
3 identification theorems. No manuscript/main changes or merge,
no new project axioms or explicit sorry.
Next: real-root diagnostics, integrate when green, then review
all manuscript hypotheses and external theorem interfaces.

## 09 phase 89 (2026-12-01 JST)

Resumed 7dcc226. #485 focused (46567672255 job 142370630791)
SUCCESS, all three PrimalRealRootAudit dependency outputs standard
propext/Classical.choice/Quot.sound only, no sorryAx. Root import
78df3a0; integration CI pending. Full build #485 still running at
last check. Actually reopened author PDF text for KY2017 and
WoLLIC2023; attempted five screenshots, all cache miss.
Documented source interfaces in PAPER09_SOURCE_INTERFACES.md.
In particular distinguish Theorems 3–4 from 5–6, and 7 from 8;
property (d dagger prime) three blocks and cardinality (not length)
bounds. No external axioms introduced.

New CFG.GrammarHomomorphism f8bc706 and
Learning.ExtendedFiniteSoundness b65a00e / 5cb2bff:
least-language transport via mapped nonterminals, stable closure
and sound inclusion, finite-target correctness conditional on
full-data reset coverage, and stage coverage from a selected
bounded guarded SPP. Nine independent axiom checks ef13c5c,
workflow 1bc3302. CI pending. Need prove full-data reset coverage
for H_n using exact quotient tests and normalized atoms; general
Theorem 8 and cardinality property remain external. Coverage
updated. No manuscript/main edits or PR merge, no explicit sorry
or project axioms.

## 09 phase 90 (2026-12-01 JST)

Resumed 4d9eb00. #490 focused 142374906920 reached
ExtendedFiniteSoundnessAudit, still in progress at last check;
#493 queued/starting. No new successful proof audit claimed.
New Learning.ExtendedDeletedIdentification (55e0a62):
full_sample_factor_coverage, queryRepresentative_of_global_min,
uses_mono, extended_deleted_full_reset_coverage (global
minimal normalized atoms selected when full finite target
sample has arrived), extended_deleted_stable_identifies,
extended_deleted_identifies. Combines finite stabilization
with actual language equality and SPP, rather than asserting
correctness from stabilization alone. Six axiom checks
80a4be9, workflow 8910d4d. All pending CI.
Directly reopened both author PDFs this phase:
swvwfckp.pdf page 7–8 (Theorems 3–6);
wollic2023.pdf pp. 12–15 (Algorithm 3, Theorems 7–8,
parameter k discussion and nested (d dagger prime)).
Screenshot attempts p6, p12, p14 (zero-indexed as appropriate)
returned cache miss. Source review is textual. Updated source
interface record to grounded phase 90 confirmation.
General infinite-target convergence and cardinality guarantee
remain external. No manuscript/main edits, PR merge,
new project axioms or explicit sorry.
Next: actual #490 and new audit diagnostics; repair; integrate
only independently verified modules. Review source/Lean model
differences (e.g. epsilon in sample factors and initialization)
and remaining manuscript statement equivalences.

## 09 phase 91 (2026-12-01 JST)

Resumed 4970157. #485 both jobs SUCCESS; #490 focused
142374906920 SUCCESS, build still running at last check.
Read focused logs: six ExtendedFiniteSoundnessAudit
axiom-dependency entries (other three declarations print
no axioms or are not counted by the dependency-entry filter);
all reported standard propext/Classical.choice/Quot.sound,
no sorryAx in log. Integrated verified audit into Paper09.Audit
(1a711c6); integration CI pending. #496/#498 still in
earlier audit steps; no actual diagnostics yet for
ExtendedDeletedIdentification. Made normalized-frame context
membership explicit (50f02a0), a preventive elaboration edit,
not a response to a compiler error.
New Learning.ExtendedIdentificationLowerBound (86dab71):
extended_short_start_identifies_long_additional combines
the existing audited strict-order quadratic initial datum
and additional-word exponential obstruction with the new
finite-family correctness theorem, asserts eventual stable
correct grammar and long additional datum at EVERY stable
stage. Audit 62dbffe, workflow b4d0b2c; pending CI.
No claim of external cardinality guarantee, general
infinite-target Theorem 8, or source-model equivalence.
No new source lookup in phase 91. No manuscript/main edits,
merge, explicit sorry or project axioms. Next check real
#496/#498 and joint audit logs; repair before integration.

## 09 phase 92 (2026-12-01 JST)

Checked actual GitHub Actions #505 (46570594928, 5637099): both jobs SUCCESS, including the deleted-language Algorithm 3 identification audit, joint identification and exponential data-length audit, full library build and textual guard. Real-root audit already imported and verified in that baseline. Updated coverage/interface records to distinguish those successes from pending work.
Added explicit named frame witnesses to Families.FrameCFG (Prop 4.3): unaryFrame (k+1-A.val) and the empty root frame, using the already verified deletedLanguage_inner_frame/root_frame and exact grammar semantics. Added root axiom checks and imported the two verified focused identification audits into Paper09.Audit. All phase 92 source changes require their own CI; no main/manuscript changes. General external KY/WoLLIC results, cardinality guarantees, and source-model equivalence remain separate tasks. No explicit sorry or new axioms.

## 09 phase 93 (2026-12-01 JST)

CI #506 focused job SUCCESS; build job passed Build 09 audit first and was running Build library at last observation. Added candidate supplementary proofs: TypedKernelFiberMinimum (rem:Ln-sU, generic per-fibre witness and concrete clean-word lower bound); FlatDeletion (ex:flat(ii), explicit language, replacement, capture, finiteness and untyped lower bounds). Imported into root audit with axiom checks. New statements require CI; no claim of successful elaboration yet. No manuscript/main edits or explicit sorry/new axioms. General external learning theorems and remaining flat-example upper/frame lower bounds are not proved here.

## 09 phase 94 (2026-12-01 JST)

Read actual #506/#507 results and #507 build log. Phase 92 all jobs SUCCESS. Phase 93 TypedKernelFiberMinimum compiled; FlatDeletion failed on reserved word prefix and split_last nil length simplification. Renamed flatPrefix and explicitly simplified List.length_nil. Added typed kernel and squared/real total lower wrappers and their root axiom audit entries. No changes to main/manuscript or explicit sorry/project axioms. New proofs pending CI. Flat upper/frame lower and external learning guarantees remain.

## 09 phase 95 (2026-12-01 JST)

CI #508 still running when checked. Added FlatFramePresentation candidate for ex:flat(i), including exact grammar and tag-frame equality rather than only an abstract presentation. Added axiom checks to root audit. Observer ideal instantiation, production total length, and ex:flat(iii) remain. No main/manuscript changes, no explicit sorry/project axioms. New code not yet compiled.

## 09 phases 96–100 (2026-12-02 JST)

New results of the IJFCS version (main 4407a92). Phase 96: thm:principal (Theorem 4.7) via rejection-preserving prefix/suffix compression for kernels with several words (CFG/KernelContextCompression); repaired FlatFramePresentation (#509 errors). Focused #510 SUCCESS, standard axioms. Phase 97–98: lem:capture-left (Lemma 6.9) with the second left-edge chain, and thm:tagged(b) (Theorem 6.10(b)) for the tagged family over Letter ⊕ Tag; one elaboration repair; focused #512 SUCCESS. Phase 98–99: prop:nonprincipal(b) (strengthened to any grammar with S → AC, A → a₁|a₂, C → k₁|k₂) and total-length halves via production budgets; focused #513 SUCCESS after repairs. Phase 100: prop:nonprincipal(a), the grammar G^V_n, its language and kernel SPP; focused #514 SUCCESS. Integrated the five audit modules into Paper09.Audit (this commit; root CI pending). Not formalized: prop:nonprincipal(c) and thm:tagged(a) (explicit upper-bound constructions, computer-checked). No explicit sorry or project axioms.

## 09 phases 102–105 (2026-12-02 JST)

Phase 102: prop:nonprincipal(c) (Paper09/NonPrincipalInlined): pointer parsing, reversal, the inlined grammar and its context presentation (ℓ ≤ n+1, attained); focused #516 SUCCESS. Phase 103: thm:tagged(a) semantics and parameters (Paper09/TaggedPresentation); focused #517 SUCCESS. Phase 104/104b: exact production length 28n−22 of H_n and total length 2n²+42n−19 of the tagged presentation (Paper09/TaggedTotal); #518 failed on two redundant `ring` calls, #519 SUCCESS. Phase 105: integrated the three audits into Paper09.Audit (root CI pending at authoring). All results new in the IJFCS version are now formalized. No explicit sorry or project axioms.

## 09 phases 106–107 (2026-12-02 JST)

Phase 106/106b: rem:Hn-total exactly (kernel words 3·2^n+n²+2n−3, total 3·2^n+n²+30n−25) and the typed wrapper of cor:capture-total (Paper09/HnTotal); focused #522 SUCCESS. Phase 107: HnTotalAudit integrated into Paper09.Audit; coverage notes that every numbered result except the cited fact:ky now has a Lean declaration.

## 09 phases 108–110 (2026-12-03 JST)

Phase 108: ex:flat(iii) (Paper09/FlatFrameLowerBound): terminal witness at the lowest node containing the b of z_i, context bound via reachable frames, injective code, `4·2^n ≤ total²`. Phase 109: ex:flat(i) observer part (Paper09/FlatIdealPresentation): s♭, Prop ideal instance for the exact flat grammar, generic production-length bound for allowed refinements, total length `≤ 18(n+4)²`. Phase 110: rem:Ln-sU (Paper09/LnRefinements): s_U refinement of G_n with the strong 1-FCP (contexts `≤ 2n`) and the parity refinement with the strong 1-FKP (kernels `u_i`, `[u_{i-1}u_{i-1}]`), both of size O(n). Phase 110b repaired #524–#526 elaboration errors; focused #527 SUCCESS, standard axioms only. Phase 111 integrated these audits into Paper09.Audit (#528). Phase 112: rem:ideal-examples (Paper09/IdealExamples), both instances of Prop ideal on G_n (s_U with I = {ζ}; t = min(#◁,2) with I = {2}, using suffix rigidity for the context (⟦, u_{n-1}⟧)); focused #529 SUCCESS. Phase 113 integrates it (root CI pending at authoring).
