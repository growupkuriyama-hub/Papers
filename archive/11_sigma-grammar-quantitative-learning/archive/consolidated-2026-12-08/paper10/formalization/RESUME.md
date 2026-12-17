# Resume

Fetch branch `10/lean-formalization` from `growupkuriyama-hub/Papers`. Read PROGRESS, ROADMAP and THEOREM_MAP before starting. Work under this directory, push meaningful steps without a force update, and compare the remote ref after each push. Preserve the baseline commit and the archived draft; merge verified, scoped changes to main through a passing pull request; do not edit either manuscript merely to describe formal verification. Begin by setting up the pinned compiler and implementing the minimal tree/context and positive-evidence libraries.

Build the project as described in README. Run `lake env lean Audit.lean` after adding audited results; refresh PROGRESS and THEOREM_MAP. If the normal Mathlib cache cannot be accessed, report the failure separately from source validity. Use the initial verified `Distribution` and `Evidence` modules directly. For existing work, the in-repository `kuriyama-mathlib/bootstrap` branch contains CFG, learning, and Paper09 audit modules; its toolchain is v4.31.0-rc1. The TCS Phase 6 branch projects use v4.24.0. They are references, not imported dependencies: their derivation objects are string-oriented and their toolchains differ. Compare their typed-refinement patterns before generalizing them to ranked trees. The 09 strict-context-pump branch has review notes but no Lean source tree.

Current frontier: connect `P10.ordered_word_switch` and `P10.noncommutative_zero_product_block`/`P10.davenport_spec` to the linear context-word representation, without weakening Theorem 3.6. Continue the rare-type grammar using `P10.TwoContext.relative_root`.

`P10.Pumping` now gives factored derivations and the exact no-repeat obstruction. Next connect it to all positions in a derivation and the cardinality of realized pairs, then attack the antichain bound. The theorem statements and their status in THEOREM_MAP take precedence over informal phase descriptions.

Checkpoint 6: `P10.RTG.height_le_realizedPairs` closes the height-counting step. Next use `P10/Paths.lean` as the height input for the big-node/cut bound.

Checkpoint 7 adds `BigNodes` and `Cuts`. Start by connecting `Cut.plug` to algebra evaluation over its independently indexed holes. Then prove the generic finite-cancellation size bound and connect linear groups.

Checkpoint 8 proved Theorem 3.10. `Cancellation` and `Thickness` expose linear contexts with positional hole numbers, exact cancellation number and the constructive bound. Start the stronger finite-group path from `Conjugation`, `ZeroProduct`, and the reusable frontier machinery.

Checkpoint 9: `GroupWords` implements compositional word flattening and exact label multiplicity. Continue the ordered neutral switch proof with distinct labels, then instantiate at threshold θ.

Checkpoint 10: Theorem 3.6 is complete. `GroupThickness` gives both thresholds and the precise inequality chain. Continue with `TwoHoles` and the rare-type construction, or characteristic-sample transport; do not redo the group proof.

Checkpoint 11: `RareFamily` verifies semantics, unique rare tree and size recurrence. `RareEvidence` checks filtering and the evidence implication once class membership is established. Resume at explicit grammar compilation (template subtree states; disjoint root occurrences, role constraints, and size estimates), not at rarity itself.

Author direction (2026-12-06): use the work branch for verified changes and merge passing batches to main by PR. Never state Lean verification in the English or Japanese article. Edit the article only for justified mathematical corrections, synchronizing both languages and PDFs. PR #192 merged checkpoint 11. `MacroGrammar` next needs the concrete rare templates and witnesses for its side conditions.

Checkpoint 13: `RareMacro` is a finite explicit RTG with the correct language, but includes root templates in its auxiliary set. Do not rely on determinism before excluding duplicated root roles and proving the disjointness conditions. `MacroContexts` contains the matching/context proofs.

Checkpoint 14: use `PreciseRareGrammar`, not the initial all-aux `RareMacro`. The precise grammar now satisfies the role conditions and gives a substitutable target. The remaining quantitative work is the linear rule/thickness budgets and the final theorem. PR #193 merged the preceding regular-language implementation.

Checkpoint 15 completes Theorem 5.5, also checking precise rule/ordinary-thickness budgets and the required nonempty deletion witness. Start from ExponentialLower when proving its corollaries. No change to a mathematical statement or assumption in the manuscripts was required by this proof.

Checkpoint 16: the semilattice corollary is locally verified and separated from the already merged general lower-bound checkpoint. If its CI passed but its PR is still open, merge it after checking its exact head. Next target the Boolean boundary or characteristic samples.

Checkpoint 17: `Recon`/`ReconFinite` establish Theorem 4.2 with the quotient RTG. Continue the characteristic sample using that exact operator.

Checkpoint 18: `CharacteristicBound` verifies the exact total-size upper bound for the actual learner. Use it, rather than re-proving the sample map, in the finite-group corollary. The trimmed grammar uses productive derivation contexts, avoiding the unproductive-sibling ambiguity of raw reachability.

Checkpoint 19: Corollary 4.5 and the conservative TxtEx argument are checked. Next, use `GroupThickness`/`Conservative` for affirmative learning claims and `ExponentialLower` for negative ones; verify the full Boolean affine/non-affine dichotomy and then the finite classification certificates.

Checkpoint 20: `BooleanBridge` links the two-element observer to the Bool cube. The remaining lower-bound task starts from `nonaffine_observer_has_binary_boolean_restriction`: plug ground constants at the fixed arguments, build the polarity/negation contexts, and prove constant ordinary thickness for the representative theorem (not merely linear). Do not redo the square derivative or 16-table check.

Checkpoint 21: `P10.BooleanContext` realizes the normalized rooted two-hole conjunction for the rare value opposite the output polarity. Both sides of Corollary 5.7 compile. For Theorem 3.20, the cheap alternative is a ground representative of the other type at every level; start level 0 with both ground representatives and use the rooted conjunction at each positive level. Instantiate every auxiliary template with the cheap tree to bound ordinary thickness independently of depth.

Checkpoint 22: `ConstantThickness.lean` closes the two-element theorem; `FiniteMacros.lean` counts shared ground/auxiliary templates and proves bounds from an arbitrary tuple of level representatives. Proceed to Theorem 3.13 (quotient plus frontier argument) and then 3.14 (order-sensitive congruence transfer and pigeonhole).

Checkpoint 23: the congruence quotient upper bound and ordered term-condition bound are checked in `CongruenceBound.lean` and `Sequential.lean`. `SequentialTower.lean` gives the iterated recurrence and polynomial bound; only the ordinary commutator-solvability bridge for Corollary 3.15 is open. For Theorem 3.17 represent switch sets of child contexts independently (Boolean assignments indexed by holes are convenient); use injective translations and full sensitivity to prove strict growth in possible outputs at branching nodes.

Checkpoint 24: `SwitchSets.lean`, `ForkGrowth.lean`, and `CancellativeLayer.lean` finish the strict branching proof and match the exact cancellation upper bound. `MixedTower.lean` proves the mixed iteration. Next check Example 3.19 explicitly: use the six unordered unequal pairs and translation closure to establish the 4-element table has no intermediate congruences, and use one witness for each choice of first variable of (x*y)*(z*w). Then target the group-word extension lemma or finite classification.

Checkpoint 25: `Quasigroup4.lean` uses the displayed table, a two-translation certificate for each unequal pair, and a polynomial witness for each first variable. `QuotientEmbedding.lean` proves embeddings survive sequential quotients when all sequential congruences restrict to equality. Next use polynomial word flattening for the group-word extension or formalize the minimal-ideal semigroup obstruction (and record any external semigroup results separately).

Checkpoint 26: `SemigroupObstruction.lean` proves the actual semigroup lower branch and long-product nilpotence modulo the ideal. `ReesTranslations.lean` gives the two actions in supplied Rees coordinates. To advance 5.12, prove eSe coincides with its fixed outer-coordinate group when e is in K; outside K use the two idempotents already obtained. Then formalize the three successive congruence shapes (same outer coordinates, rectangular-band collapse, successive zero ideals); keep the structural Rees representation as a separate obligation. No change to the manuscripts is needed from these results. The newest main, not the older local TeX, already states the characteristic-sample and locking-sequence scope explicitly.

Checkpoint 27: `ReesCorners.lean` proves the local-group equivalence in supplied Rees coordinates; `ReesRelations.lean` constructs the two concrete congruences. Start with the factor for adjacent ideals: if J is the lower ideal and I*S ∪ S*I ⊆ J, the image of I is sent to the absorbing zero by every multiplication and is the only nonsingleton class. A linear polynomial is constant on the product of relevant classes unless it is a single variable. Then prove the rectangular-band factor and the group-coordinate factor (flatten products left-to-right). Distinguish the finite-minimal-ideal representation theorem from these verifications and do not count the main classification until all directions are checked.

Checkpoint 28: `ReesAdjacent.lean` discharges the adjacent absorbing layers. For the rectangular-band layer show that each output coordinate is constant or depends on one variable across the fixed class box; then verify the resulting term condition.

Checkpoint 29: `ReesRectangle.lean` discharges the rectangular factor. For the group-coordinate layer use a word indexed by the left-to-right hole order, with dummy leaves for holes fixed outside the ideal. Then package the finite ideal sequence into quotient towers.

Checkpoint 30: all three kinds of Rees layer now satisfy the relevant term conditions. Finish assembling the quotient towers by transporting along the embedding of an iterated quotient into its direct quotient; then prove the explicit polynomial bound and delimit the external representation theorem.

Checkpoint 31: the semigroup upper bound is complete under supplied Rees coordinates. Construct a chart directly by picking an idempotent e in the minimal ideal; the finite corner eSe is a group, then normalize the left and right sections and verify uniqueness by multiplying by e.

Checkpoint 32: the finite-semigroup theorem is complete. For 5.10 begin the three-element closure checker: represent a subtree by its base and set of outputs under nonempty switches, prove exact product/union semantics and a capped saturation certificate. Python certificate data are not Lean proofs until the validator is sound and the entries have been checked.

Checkpoint 33: `BinarySwitchBridge.lean` turns verified cap tables into a cancellation bound; `SwitchCheckerExample.lean` gives a cyclic-table test and the exact range of nonleaf values. Next export the capped arrays for the 837 cancellation tables, verify in bounded chunks, and add a sound context witness checker plus ranking and quotient variants. Keep the coverage count unchanged until the exhaustive guarantees and category totals are kernel-verified.

Checkpoint 34: both the lower witness checker (`ConjunctionCertificate.lean`) and cancellation cap checker are sound. Next export a concrete translation trace for each supplied lower witness, check the 837 cancellation cap maps in batches, and prove closure-completeness for excluding absolute witnesses before counting the 24 relative-only cases; remaining rankings, congruence and solvability certificates still need separate work.

Checkpoint 35: the lower corpus (18,606 distinct encodings) builds in `P10.ThreeCorpus.AllLower`. To regenerate rows run `python scripts/gen_lean_lower.py ../research/three-element-certificates/three-certificates.jsonl.gz P10/ThreeCorpus`. Next prove that codes distinguish operations, and check absolute-context exclusion on the 24 proper-support rows and capped cancellation on the 837 upper rows.

Checkpoint 36: the lower side is fully checked, including the 24 proper-only tables. All 837 cap-3 upper rows pass. The next verification is the term-matrix closure for all 1,077 upper rows, then the individual ranking/layering/quotient refinements. Matrix data must be kernel-verified, not merely generated; partition coverage should check the merged code lists against List.range 19683.

Checkpoint 37: the quantified ternary dichotomy, data equivalences, and ordinary term conditioning now pass. To finish the exact positive-side priority refinement, verify the cost-ranking and layered bounds, plus the affine two-element quotient with same-block cancellation cap 2. Do not rerun the lower corpus or the central matrix proofs to rederive the main split. For reproducible matrix banks run `python scripts/gen_central.py ../research/three-element-certificates/three-certificates.jsonl.gz P10/ThreeCorpus/AllCentral.lean`.

Checkpoint 38: The four upper priority buckets now close 5.10. Next formalize the unary cycle example (3.8) using a chain normal form and the equivalence between residues modulo coprime factors and residues modulo their product. General finite decision procedures and their cost bounds (5.8–5.9), the data-algorithm time analysis (4.3), and the general ordinary-to-sequential solvability bridge (3.15) remain open in the proof inventory.

Checkpoint 39: Proposition 3.8 is complete in `P10/UnaryCycle.lean`. Next formalize the finite decision procedures (5.8) and polynomial two-element procedure (5.9). The runtime statement (4.3) and ordinary-solvability bridge (3.15) remain.

Checkpoint 40: `P10/RankDecision.lean`, `P10/FiniteGround.lean`, and `P10/FiniteContextOrbit.lean` are compiled. Next finish the two-value search by composing both pair orbits with the four-output orbit at each split node; then audit search work, not just state count. For 5.8(1) also enumerate the allowed input/accepting subsets and use the synchronized test on the resulting finite input grid. For 5.8(2) an independent pumping/fixpoint proof for the nonempty-switch value sets is required.

Checkpoint 41: `P10/TwoValueDecision.lean` proves the correctness of the general two-value decision algorithm; `TWO_VALUE_COST.md` gives an unaided by runtime model work bound for its indexed implementation. Next extend the context orbit to the full finite input grid for arbitrary supporting and accepting sets; for 5.8(2), prove the hole-count pumping/fixed-point bound separately.

Checkpoint 42: `P10/ConjunctiveDecision.lean` settles 5.8(1). `P10/GeneralSwitchSummary.lean` is the exact compositional semantics for 5.8(2). Next use capped hole counts on finite switch states to decide each cancellation threshold and prove the unbounded pumping cutoff.

Checkpoint 43: fixed-threshold cancellation is complete. Follow `CANCELLATION_CUTOFF.md`: maximize the attainable hole count at each good state under a boundedness assumption, compose maximizing witnesses, compress the finitely many ranks, and derive the uniform cutoff before implementing the least-bound search.

Checkpoint 44: all of Proposition 5.8 is kernel-checked. Remaining numbered entries: 3.15 (ordinary-to-sequential solvability), 4.3 (update time), and 5.9 (formally costed implementation; algorithm correctness already checked). For 4.3, verify occurrence/context pair enumeration before assigning time to interning and union-find.

Checkpoint 45: for 4.3, occurrence rows, the exact generating relation and rule count are verified in `P10/OccurrenceRows.lean`. Next connect compressed subtree and context keys to these rows and count data structure operations rather than the costs of constructing explicit contexts.

Checkpoint 46 closes 3.15 in `P10/OrdinarySolvability.lean`. The ordinary term condition is quantified over ranked polynomials with repeated variables; no ternary-catalogue assumption. Only 4.3 and 5.9 have outstanding formal cost models.

Checkpoint 47: the two remaining entries are purely implementation-cost gaps. `P10/OccurrenceInterning.lean` and `UPDATE_TIME_COST.md` cover the key and representative-edge model; next refine the plan to an explicit memory/dictionary and union implementation. `P10/TwoValueWork.lean` ties exact acceptance to a polynomial core scan meter; next account for indexed preprocessing/storage in the same cost model. Do not equate the Lean Finset runtime with that model.

Checkpoint 48: `P10/IndexedObserverSetup.lean` is an executable indexed implementation, and `P10/IndexedObserverCost.lean` proves a complete polynomial budget formula. Couple the actual per-candidate setup and orbit measurements to the formula before closing 5.9. For 4.3, `P10/WeightedUnionCost.lean` has a union-by-size parent update and logarithmic root bound; next connect root equivalence and component sizes to the occurrence-edge execution, and cost ordered dictionaries.

Checkpoint 49 closes 5.9 in the stated indexed word-RAM model (`P10/IndexedObserverEnumeration.lean`). For 4.3 only the ordered dictionary and end-to-end cost are outstanding. The graph phase now has exact component counts, correctness for the edge stream and a logarithmic union budget in `P10/WeightedUnionCorrectness.lean`. Next connect a verified balanced comparison dictionary (or level-batched comparison sorting) to the key stream; do not count native Lean timing as the word-RAM model.

Checkpoint 51: `FlatTrieLearner` is executable and costed; `FlatTrieReplay`/`FlatTrieDependencies` verify stable visit keys, `FlatTrieSubtrees`/`FlatTrieContexts`/`FlatTrieObserver` verify the fixed tables, and `fixedLearner_observed_classes` is the semantic composition lemma. Next construct the certified occurrence representation from arbitrary sample trees (postorder child indices, preorder parent/slot and root flags), and prove same arrays/rule list for the executable and proof-side register passes.

Checkpoint 52 (also check branch `10/lean-flat-output` while PR #222 is still pinned): `CertifiedFlatLearner` reuses the proved register passes and budgets their full indexed execution; `CertifiedFlatOutput` connects numeric representatives, start flags and productions to the abstract grammar. Next define a postorder occurrence emitter for arbitrary samples in linear word-RAM work, avoiding repeated subtree-size computation, and derive the `FlatSubtrees` / `FlatContexts` premises. The smoke test runs with `lake env lean scripts/CertifiedFlatLearnerSmoke.lean`.

Checkpoint 53 (staging branch `10/lean-occurrence-emitter` while PR #224 is pinned): `OccurrenceEmitter` emits one postorder node per occurrence and one patch per non-root. `PostorderPositions` is the proof-side reference layout, not an efficient traversal. `FlatParentCertificate` supplies `FlatContexts.wordsStored` from exact symbol/child/parent metadata without asking for a global executable tree encoding. Next prove that the emitter’s blocks correspond to the reference numbering, that each child has at most one parent patch, and that both `rawParents` and the checked child conversion succeed and store those exact values. Finish the word-RAM charge for linear array materialization. Do not mark 4.3 complete just from running the smoke tests.

Checkpoint 54: `compileFlatSample_total` and `runTreeLearnerChecked_total` prove validation never rejects a genuine tree sample; `toCheckedFlat_fields` and `emitForest_parents_exact` recover the raw metadata. `compileFlatSample_work` bounds compilation by 58 words of charged work per input node in the declared RAM accounting (not native timings). `emitTerm_rootRow` gives the exact root row and `TermPosition.child_frames` gives the canonical reference decomposition. Next prove a block-preservation lemma for `emitBatch`, then by structural induction align the reverse rows and link stream with `forestNumber`; apply `FlatParentData.internedContexts` and the existing exact output theorem to the resulting metadata. Staging branch `10/lean-occurrence-emitter` is deliberately separate until PR #224 merges.

Checkpoint 55 supersedes the earlier open tasks: `P10.Reconstruction.updateTime_exact` closes pointwise layout refinement and combines the time budgets. Baseline coverage 31/31. After CI and merge, the pinned inventory can be re-audited for manuscript/implementation correspondence. Do not modify manuscripts solely to describe verification. The complete checkpoint is staged on `10/lean-occurrence-emitter` until PR #225 merges.
