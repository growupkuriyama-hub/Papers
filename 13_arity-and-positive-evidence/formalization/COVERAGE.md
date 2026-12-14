# Coverage of the current Paper 13 manuscript

Current manuscript: [`423ea732`](https://github.com/growupkuriyama-hub/Papers/tree/423ea732/13_arity-and-positive-evidence), PDFs refreshed at `eb465df1`,
with only introductory and reference edits since `ed4ea097`. Proof baseline: Stage 5
[`b0f324b9`](https://github.com/growupkuriyama-hub/Papers/tree/b0f324b9/13_arity-and-positive-evidence)
(PR #707). The degree and period changes in PR #723 preserve the audited
statements; checkpoint 237 verifies the newly printed consecutive-batch
calculation separately from the previous replay proof. Checkpoint 238
verifies the shared image-floor argument on actual parses and the
revised consecutive-diagonal replay and selection. The subsequent
introductory edits do not change those statements or proof bodies.
The preceding bilingual trim repair entered in `500d92db` (PR #703).
For the Stage-5 proof changes, see [checkpoint 221](checkpoints/221-stage5-telescoping-rule-cost.md).
A verified earlier proof is not presented as validation of a new algorithm.
PR #652 added the numbered presentation and measure definitions and
the geometry lemma (source `a1da0fe8`), followed by an explanatory
footnote (`86e202a2`). Section 9's proposition is unchanged.
Revisions `e6851d8f` (PR #644, the two-hole illustration) and `d87cc0a5`
(PR #639, independence from TCS #1) update the introduction in both
editions; numbered statements and proof bodies are unchanged.
Both abstracts were revised in `2f621d07` (PR #626); the Stage-4 theorem
statements and proofs are unchanged.
The original provisional source `eba36a2d` is retained as a historical
reference. The rows below are numbered against the current English PDF
and TeX labels; numbered examples are separated below. **Partial** means
a reusable proof component, not formal certification of the row.
**Open** means no current statement has been mapped yet. A row can be
marked **Complete** only when its Lean theorem matches the printed
hypotheses, conclusion and measures, with a named audit entry.
The manuscript advanced to [`503359b1`](https://github.com/growupkuriyama-hub/Papers/tree/503359b1/13_arity-and-positive-evidence)
(PR #723 plus introduction edits) during checkpoint 235. Proposition 9.2 is
unchanged in both source files. The revised proof routes in the degree
and period sections still require separate statement-by-statement
reconciliation; their previous checked statements are not retracted. Checkpoints 237–239 reconcile the revised path, including its actual downstream caller.

**Section 2 renumbering (14 December, later).** Section 2.2 now states Definition 2.2 `def:mcfg` (good MCFGs, conditions (G1)–(G3), presentations), Definition 2.3 `def:measures` (size, nonterminal parameter, rule thickness) and Lemma 2.4 `lem:geometry` (interval geometry, \(\tau\le T\le|G|(1+\tau)\), contexts \(E_A\)), formerly prose. Hence `lem:nonadjacent` is 2.5, `th:main` 2.6, `th:completion` 2.7 and `prop:sharper` 2.8; the statements are unchanged.

**Size notation (14 December, after the stage-4 target).** The manuscript now writes the size \(g(G)\) as \(|G|\), as in TCS #1, with the same definition. In Section 7.3 and Appendix C the CFG size \(|G|\) is now this count instead of rules plus right-side symbols; the two differ by at most a factor of two, and the upper bounds stated there are monotone in the size. The rule thickness \(T\) and all numbering are unchanged.

**Stage-4 alignment.** Revision `606e14b5` (PR #613; PDFs rebuilt at `90f96a8e`) moves the quantitative clauses to Proposition 2.5, numbers the rule test and the positive binary normalization, and splits the fixed-cap corollary from the no-cap operator. Proposition 9.2 keeps its statement but replaces the manuscript's hardness reduction by Fleischer–Jack's DFA construction. The older verified graph reduction is retained as an alternative.

| Number | TeX label and result | Status | Correspondence / next gap |
| --- | --- | --- | --- |
| 2.1 | `lem:onecontext`: One context, one class | Complete | `P13.TupleContext.one_context_one_class`, `context_determines_length`, and `rectangle` hold for every arity. The condition and actual filling agree with the earlier APIs at arities one and two. Audited in `Audit.lean`. |
| 2.4 | `lem:geometry`: Geometry and short witnesses | Complete on revised main; historical rule-only trim refuted | `addressed_node_intervals` gives exact disjoint positions, gaps and literal factors. `corrected_geometry_short_witnesses` gives the exact least positive rule thickness, both inequalities, the per-rule letter bound and common contexts (the root is the single hole). The numerical bound does not require goodness or non-adjacency; see `exact_geometry_thickness`. The new trim convention is justified by `prune_only_unused` and `geometry_after_pruning`. The Stage-5 telescoping and exact minimum-excess path identities are checked in checkpoint 221, including zero-weight cycles. |
| 2.5 | `lem:nonadjacent`: Non-adjacency is a normal form | Complete | `nonadjacency_normal_form` compiles actual native rules, simulates both tree directions with interval projections, and trims by successful uses. It preserves the positive language and exact maximum shortest-nonterminal yield, bounds rank and fan-out, and proves `g_new <= 2^(f-1)*g` and the printed thickness bound on the same counted grammar. |
| 2.6 | `th:main`: Evidence | Four uniform equivalences and concrete capped operator/query bounds verified | `evidence_boundary` proves all four iff statements on the printed grammar-size and thickness measures, with the actual compiler/learner on the positive side and the same long word on the rank-two failing family. The finite table counts are explicit. Native query assembly and saturation from an explicit roster now have polynomial work bounds for fixed caps (checkpoint 91); The concrete ordinary/reduced operators now have complete construction and membership budgets from raw data at fixed caps (checkpoint 94). The one-hole executable update, with explicit grammar output, is also metered. The ordinary/reduced exact first-repeat prefix drivers carry the full evidence-prefix bounds (checkpoint 95). |
| 2.7 | `th:completion`: Independent observation | Complete | `independent_observation_classification` proves all four equivalent assertions on the same exactly counted good-MCFG model, with a uniform rank-independent polynomial; `independent_observation_failure` verifies exponential class growth and the unique long completion on the linear-size, linear-thickness rank-two family. `restricted_identity_representatives` and `restricted_joint_representatives` verify the fixed bounded regular covers and the identity / metered representatives. |
| 2.8 | `prop:sharper`: Quantitative forms | Verified in the fixed-typing operation model | `quantitative_fixed_rank` connects the actual fixed-cap update to linear sample cardinality and polynomial evidence cost; `evidence_boundary` and `diagonal_required_word` cover uncapped cost and the shared rank-two hard word. `quantitative_representatives` gives a fixed bounded regular codomain with length-preserving quadratic-debit representatives. `independent_observation_failure` and the restricted-class growth dichotomy give the two negative conclusions. |
| 3.1 | `lem:minimal`: Minimal ideal | Complete | `minimal_ideal_iff_minimum_image` gives both directions for an arbitrary faithful action on a finite set. The former pair-graph lemma is now 9.1. |
| 3.2 | `lem:idem`: Idempotents | Complete | `idempotents_all` and `finite_monoid_group_iff` give existence below every idempotent and the exact minimal criterion. The former group statement is still verified but is no longer a clause of Lemma 3.2. |
| 3.3 | `lem:restricted`: Restricted tests | Complete | `minimal_subset_safe`, `all_tests_iff_paper11`, `restricted_bounded_cover` and `exponential_outside_safe` verify the four parts. |
| 3.5 | `th:test`: Uniform reduction | Complete | `P13.Collect.uniform_reduction_metered`: executable reduction, type/length/count/distribution preservation, one fixed bounded regular codomain, degree `k=|A|^c` for both the codomain and the quotient, and quadratic debit in the fixed-alphabet unit-cost list-cell model. The allowance is constant on the finite cut table; this is not a backend or wall-clock result. Audited in `Audit.lean`. |
| 4.1 | `lem:weight`: What a context determines | Complete | `P13.Completion.context_determines_weight` proves equal total weight for two typed occurrences in a positive shortest completion. Separate slot segmentations are permitted. The shared accepting context need not pass any independent test. Audited in `Audit.lean`. |
| 4.2 | `lem:height`: Annotated height | Complete | `P13.MCFG.ATree.exists_annotated_height_bound` constructs a run annotation on the same shortest parse and bounds every path by `N*q^(2*f)`. A repeated label gives a shorter yield or the same yield with fewer nodes. The epsilon-free slot-pattern NFA and the minimal-node tie-break for an actual shortest completion are connected in `shortest_parse_height`. Audited in `Audit.lean`. |
| 4.3 | `lem:move`: Moving powers | Complete | `P13.move_idempotent_powers`: any positive word of idempotent type with a fourth power occurring in the language licenses the two-hole switch across every positive gap and in every exterior. Checked in `Audit.lean`. |
| 4.4 | `lem:savings`: Postorder savings | Complete | `P13.MCFG.postorder_savings` verifies all three parts on an actual left-to-right postorder trace, with exact debits, distinct savings and frontier mass bounded by height times thickness. The same recursive height is attained by an annotated path. The Stage-5 debit is the already verified `ShortPlan.debit`, not a measure of the whole intermediate word. Audited in `Audit.lean`. |
| 4.5 | `lem:equal`: The residues determine the saving | Complete | Equal finite records force equal savings on actual aligned resets. With production origins tracked through the frame, the bound applies to every actual subtree whose root is outside the marked ancestor set, without separately assuming avoidance. The marked-node charge establishes the whole-word bound (B) with the common finite record-space estimate. The concrete nested cover-set refinement is audited by `records_and_covers`: equal records and equal inserted mass force equality of nested original-position sets. |
| 5.1 | `lem:crossing`: Crossing | Complete | `crossing_bound` selects a cut in each actual binary parse, applies one of the three consecutive cases, and proves crossing record injectivity via a successful one-piece graft. The Stage-5 crossing proof uses exactly these checked steps, including the same recorded partner and two fringe offsets. No uniform piece-length assumption. |
| 5.2 | `lem:return`: Returns at constant image size | Complete | `returns_at_constant_image` proves both consecutive bare intervals return to the initial type with zero-indexed endpoints, using the faithful right action on the fresh-identity extension and exactly `2*card(S)+1` sampled prefixes. `returns_in_minimal_ideal` discharges constant image size. |
| 5.3 | `lem:powers`: Distinct powers | Complete | `distinct_powers_of_le_period` checks any two indices in (1,\ldots,R), with `period` the least positive distributional return or infinity. It uses only one-hole substitution at the equal idempotent type. |
| 5.4 | `lem:exchange`: Exchange | Complete | `exchange_bound` combines actual displayed intervals, an injective map from outer-pair fibres to middle sites, and guarded crossing. Exactly the three paper hypotheses and numerical coefficient; integer coordinates can be shifted without changing any spacing (`shift_integer_sites`, `sites_span`). Checkpoint 229 directly links `DisplayWitness.hits`, the Stage-5 `endpoint_average`, and physical crossing in `exchange_bound`; the downstream statements use this proof with their original numerical envelopes. |
| 5.5 | `lem:sites`: Sites | Complete | `sites_with_literal_replay` gives the selected labelled and disjoint aligned sites with extra copies, the exact product count implying the displayed lower bound, and the actual simultaneous word with the same padded replacement on every chosen site. |
| 5.6 | `lem:period`: Local period | Complete | `local_period_cutoff` proves the manuscript cutoff for an arbitrary subtree in a successful parse. It attains the window minima and level maxima, proves strict descent with the actual guarded changes and exchange, and gives an explicit bound of the stated order with the actual number of image sizes. Stage-5 nested-window route: `single_nested_step` selects one actual inner window, and `local_period_nested_cutoff` verifies the same explicit threshold without a universal small-window hypothesis. Checkpoint 231 makes the shortest-slot and one-hole completion bounds directly consume the new nested-window proof. Checkpoint 238 routes it through the printed common short-change bound with the front included in the image-floor budget. |
| 5.7 | `lem:width`: Width inside the ideal | Complete, including the exact numerical cutoff | `safe_width_bound` verifies the primary ordered-Ramsey implication and actual strict shortening. `safe_width_printed_cutoff` also verifies the stated number `(2*|T|!)^(3*|T|²)` for every finite type semigroup, independently of the cited general height theorem. The proof uses a compact forest of height five per positive pair and a corner-specific exponent, with the factor-three group forest for the small group case. |
| 5.8 | `lem:decomp`: One decomposition | Complete | `slot_decomposition` gives a uniformly bounded list of fixed jointly idempotent powers and length-bounded fringes in the unchanged original slot. `replace_slot_power` gives the positive residue, preserving both distribution and test. `shortest_slot_bound` also proves the polynomial bound for a single shortest slot with the actual count of image ranks. |
| 6.1 | `lem:source`: Untyped source substitutions | Complete | `P13.Lower.SourceParser.source_substitution` checks the actual five-letter family with arbitrary empty/positive cuts, identical distributions, and the length-three bound for both distinct factors. |
| 6.2 | `lem:boundary`: Recognizing a boundary | Complete | `P13.Lower.boundary_word` synchronizes every literal occurrence of the displayed marker in the exact five-symbol encoding with both outer pads; no primitive-word assumption. |
| 6.3 | `lem:encoded`: Recovering whole subtrees | Complete | `P13.Lower.padded_substitutable` proves the exact five-token padded language is substitutable even for the trivial typing, with genuine physical cuts, full boundary-token recovery, and literal splice. The Stage-5 route matches `source_band` (common prefix then suffix), `recover_destination_band` (interior marker and opposite tags), and `padded_literal_replacement` (arbitrary surrounding words). `TestCode.subOne_target` specializes it to every substitution typing. |
| 6.4 | `lem:delete`: Deleting one type | Complete on revised main; the fixed source's unconditional lock is refuted | `P13.DeleteOutputType` checks finite-state filtering, the promise and characteristic-sample exclusion. It proves locking exclusion when the deletion admits a text, and certifies the empty-deletion counterexample under the manuscript convention. The current manuscript explicitly imposes nonemptiness only for locking. The intended lower-bound family has a verified nonempty deletion. |
| 7.1 | `def:ruletest`: Rule-test operator | Definition mapped | `P13.SortedLearning.Signature.Test`, `FromTests` and the finite `Selected` realization cover observation, type equality, starts and indistinguishable rule inputs. `Test.mono` verifies persistence. |
| 7.2 | `prop:sorted`: Witness cost in a sorted signature | Complete | `selected_characteristic` verifies the name/rule witness samples for any sound selection containing these tests, including arbitrary membership-preserving observation transforms. `witness_length_cost` and `witness_count` give the precise stated size and count. |
| 7.3 | `cor:internal`: Internal classes and root types | Complete | `short_internal_classes` uses the actual shared short context and independently recovers the positive tuple; no derivability of the representative is required. `short_root_types` bounds realized positive sentence types, with a rank-independent polynomial. |
| 7.4 | `prop:ordinary`: The ordinary operator | Complete | The operator is exact, sound in every promised comparison language, and replays the full target from the stated short-name witness sample. The actual sample is linear in count at fixed rank and polynomial in cost. `ordinaryRun_correct` and `ordinaryRun_steps` meter the complete hypothesis construction and native membership from the input list, including literal blocks, actual typed tests, duplicate removal and per-letter comparisons. The Stage-5 query-length clause is explicit in `ordinaryRun_steps` (both `mass K` and `w.length`). |
| 7.6 | `lem:binary`: Binary form with short positive yields | Complete | `positive_binary_form` handles the same trimmed positive binary grammar throughout: exactly the old positive language, at most `8*|G|` labels, reachable productive labels with positive yields of length at most the original rule thickness. `Live.occurs_in_positive_sentence` supplies the actual positive context and filled derivation. An empty positive language has an empty live label roster. |
| 7.7 | `prop:reduced`: Reduced tests (no cap) | Complete | `reduced_sparse_samples_cover` gives the bounded regular characteristic sample and polynomial total cost; the uncapped finite enumeration is effective without a polynomial time claim. |
| 7.8 | `cor:cap`: Reduced tests at fixed cap | Complete | The same sample works for `max(2,r+fr+f)` or larger. Sparse conversion preserves derivations, fan-out and marked thickness, and costs at most `14g`. `fixedReducedRun_exact` and `fixedReducedRun_steps` verify the linked exact construction and fixed-cap time. |
| 7.9 | `lem:texts`: From operators to learners | Complete | `forces_inclusion`, `identifies` and `cheapest_repeat` verify comparison-language inclusion, actual grammar stabilization, and locking by the sample listed once plus a cheapest repeated word with its exact cost. The Stage-5 support guard is an explicit `F ⊆ K ⊆ L` input, not an equality claim for unsupported data. `empty_target_zero_evidence` checks the printed empty-target clause separately (the empty characteristic sample costs zero, and there is no infinite text for it). |
| 7.10 | `cor:labels`: Regular tuple labels | Complete | `regular_cell_operator` instantiates an arbitrary finite family of regular labels with actual finite DFAs, compiles their joint action to its image, transfers the label promise, and supplies the rank-independent polynomial characteristic-sample bound. `dfa_label_representative` checks preservation of both the label set and the distribution. The image roster is now computed by positive letter-action saturation, and the compiled fixed-cap query retains the exact semantics and work bound. |
| 8.1 | `cor:one`: A one-sided bound | Complete | `one_sided_semantic` needs no right grammar. `oneSidedFull` additionally computes the minimum left thickness from a numbered rule roster, enumerates the bounded cover, and charges the two actual membership charts. `marked_intermediate_bits` preserves the separate polynomial cost-width bound. This gives the stated polynomial runtime at fixed ranks and fan-outs. Stage 5 uses the new verified `stage5_inclusion_correct`, with an unmarked chart and a single source-distance chart; checkpoint 223 verifies the explicit shared-roster debit and bit envelope. |
| 8.2 | `th:boolean`: Boolean tests under a two-hole promise | Complete | `boolean_decision_exact` verifies the full computable decision for finite good presentations supplied with their finite alphabet/nonterminal lists. Positive bounded blocks and finite normalization rosters are constructed; every joint exponent set is effectively semilinear. Finite synchronized carry machines implement the Boolean existence test, with actual zero-padding acceptance and a separate empty-word bit. `boolean_empty_exact`, `inclusion_decision`, and `equivalence_decision` verify the stated applications. No complexity or general Presburger theorem is claimed. |
| 9.1 | `lem:path`: Path commutativity | Complete | `transient_iff_path`, `fibreCondition_failure_iff_pair_branch`, and `transient_bounded_regular` give the full criterion and fixed bounded cover for a faithful finite action. |
| 9.2 | `prop:graph`: Automaton-input criterion | Paper-specific proof checked; standard completeness and composition premises explicit | `transition_test` decides the literal pair-graph condition with an operation bound of `400·card(Q)^2·card(A)` in the transition table operation model. The fixed binary recognizer implements count-by-layer nonreachability with an exact input encoding and logarithmic space on every prefix. Checkpoint 216 verifies the total physical DFA-emptiness-to-typing writer, including all malformed raw sources. `proposition_9_2_core` packages these two paper-specific complexity obligations; `proposition_9_2_relative` derives completeness from the standard premises stated as hypotheses, not Lean axioms. Checkpoint 240 adds a complete physical canonical explicit-graph to DFA writer on a blank binary tape. The independent standard completeness and general composition premises are not yet proved. See Remaining work below. |
| 9.3 | `prop:certificates`: Short certificates from a table | Complete | `multiplication_table_test` gives the finite polynomial table procedure, and `table_failure_short` gives the exact two-word length bound. |
| 9.4 | `cor:intrinsic`: A test of regular languages | Complete | `recognizing_morphism_invariant`, `separate_tests` and `restrictedDecision_correct` cover invariance, separate tests and decidability for supplied finite acceptance columns. |
| A.1 | `lem:sh-rare`: Deleting one type | Complete | `filtered_cfg_exact` constructs a finite ordinary CFG preserving exactly the undeleted words, including epsilon. `filtered_cfg_substitutable` preserves the promise; `rec_must_see` and `both_characteristic_must_see` check the two characteristic-sample hypotheses. No nonempty deletion assumption is used for samples. |
| A.2 | `prop:sh-linear`: Linear factor | Complete | `all_subsets_substitutable` and `every_subset_cfg` verify all subsets. `abstract_every_word` and `native_every_word` require the entire language; the six actual rule families have the stated rank, reachability, exact size, language and both exact thicknesses. `every_reduced_thickness`, `bunf_size_lower`, and `linear_factor_cost` give the declared lower bounds. |
| A.3 | `lem:sh-heavy`: Heavy antichains | Complete | Arbitrary nullable CFG derivations support independent replay of all replacements at incomparable marked occurrences. Spacing gives the exact cutoff `2k + (k+1)(c-1)`; repeated corner data cancels through the two long buffers and shortens only a nonempty interval without changing the original yield type. Stage 5: `buffered_interval_group` writes the unchanged gaps through one idempotent and cancels only in its intrinsic group; `marked_antichain_group` applies it to actual nullable parse replay at the same cutoff. Checkpoint 230 connects this proof to A.4 and the local-group evidence bounds. |
| A.4 | `lem:sh-strings`: Short typed yields of strings | Complete | Choose a length-then-node-count minimum, eliminate repeated labels on a path, and certify the heavy-leaf antichain by actual simultaneous replay. Summing maximal RHS charges over its paths proves the exact `(|beta|+C*h*H)*tau_bar` bound. |
| A.5 | `th:sh-lg`: Local-group typings | Complete | All three parts at the stated constants. Shortest retained typed yields and short exteriors are constructed, with the exact normalized label and rule inventories. The designated-context characteristic sample has the stated quadratic size budget, and the BUNF typed thickness has its separate linear bound. |
| A.6 | `prop:sh-binary`: Quadratic data for a two-element semilattice typing | Complete | The aligned two-weight language has the exact block form, verified substitutability and the fixed commuting-fibre condition. The stated positive rank-two CFG has exact size and marked thickness; every rule has the required short witness, and the unmarked one forces the exact lower thickness. The only unmarked word is indispensable for both sample conventions. The quadratic estimate and both failures of size-polynomial times linear thickness are audited. |
| A.7 | `cor:radix`: No uniform degree for independent tests | Complete | The materialized positive binary CFG has size at most `13 d n` and exactly the radix-weighted aligned language. The two fixed onto typings satisfy the one-hole promise and the independent restricted condition. Every original rule has a marked witness of length at most `d * 2^n`; the passing language is the singleton of length `2^(d*n)`. Any thickness exponent less than `d` fails even with an arbitrary presentation-size polynomial multiplier. |
| B.1 | `lem:sh-sliding`: Sliding-factor maps are morphisms | Complete | The indexed ordered windows split exactly at the concatenation boundary at all lengths. The short exact word or long boundary and group product is a congruence, with the stated long/long formula, and yields the actual finite image monoid. |
| B.2 | `lem:sh-rees`: Sliding-factor coordinates | Complete | For the Rees presentation in the lemma, right multiplication fixes the row and left multiplication fixes the column; the group follows the ordered sliding product. The proof is linked to the actual positive-word typing and its congruence. Stage 5: `ratio_prefix` proves the common-left-multiplier identity, and `ratio_product` establishes the full three-coordinate formula by telescoping the resulting local ratios, with no commutativity assumption. Checkpoint 230 proves equality of the ratio and action factor definitions and connects the ratio proof to the actual typing signature. |
| B.3 | `th:sh-lgchar`: Local-group criteria | Complete | The exact four-way criterion is audited. The finite minimal ideal has an intrinsic Rees representation over the full idempotent corner, which is the maximal subgroup at that idempotent. Window width `|S|` suffices. Conversely the finite sliding image and its quotients cannot contain a copy of the two-element semilattice. |
| C.1 | `prop:degree`: The diagonal estimate | Complete | `diagonal_representative_bound` gives a representative of the specified type and distribution of length at most `C*N^4*T^3` for every realized type in a positive binary CFG. `diagonal_degree_eight` and `diagonal_degree_eleven` also verify the appendix consequences for actual characteristic samples and semantic locks on arbitrary CFGs, with precisely distinguished rule-use and ordinary thickness. Stage-5 Step 4 uses `ordered_batch_change` for the actual left-to-right literal product, the exact type and distribution, and its strict length saving without commutation at gap differences. Checkpoint 228 links this literal proof directly to the existing batch rank, exchange, diagonal representative, and evidence-degree chain. Checkpoint 238 verifies the subsequent start-to-start replay, exact division into full batches, and selection of the shorter half. Checkpoint 239 instantiates these batches from the original parse sites, proves their common suffix lies in the minimal ideal by a genuine strict graft, and replaces the old caller in `diagonal_power_bound` with `consecutive_family_exchange`. Both evidence degrees now use the printed consecutive route, with their previous explicit constants. |

## Compatibility with the later manuscript revision

At `cbe872fa9dcacd8b104ec838ebddd32a2d6e2c2a`, the automaton diagnostic
has the same statement and the Exchange conclusion is shortened to
O(N(Λ₀+Λ₁)²). The original exact Lean bound entails that form for
positive total allowance and positive nonterminal count. The uniform
all-input envelope and the one-site zero-allowance edge case are
audited in [checkpoint 108](checkpoints/108-physical-observed-dispatch.md).
On [later main at `3171d862`](https://github.com/growupkuriyama-hub/Papers/tree/3171d86224e9d71c8051a49c9004b03f03fee344/13_arity-and-positive-evidence),
both edge cases were corrected by the manuscript editors. The revised
Exchange envelope (with the added unit) follows with the explicit coefficient
`r+225*choose r 3` from `exchange_corrected_envelope`; only the nonempty
grammar inventory is required, not positive allowances. Lemma 6.4’s
nonemptiness hypothesis on the locking clause agrees exactly with
`DeleteOutputType.lock_forced`, and the diagonal lower bound already
passes that hypothesis. The sample-forcing clause still has no such
restriction. Proposition 9.2's manuscript statement is unchanged; the stage-4 proof route has its own checked semantic table reduction.
This comparison does not recertify unrelated later edits.

## Numbered examples

Checkpoint 196 checks examples 3.4 (marker-test direction and one-hole
growth), 3.6 (the literal two-occurrence transfer) and 7.5 (exact long
typed yield, short equivalent representative, and every rule witnessed
in at most \(n+2\) letters). Example 3.7 is checked by checkpoint 193:
the native good grammar, its exact language, the transient noncommuting
fibre, typed substitution at every arity and the failure of the CFL
pumping conclusion. Checkpoint 218
then proves the full pumping conclusion for finite CFGs and derives
`crossing_not_generated_by_cfg`; no external pumping lemma is needed.
Numbered examples are tracked separately from theorem counts.

## Verification baseline

[Checkpoint 243](checkpoints/243-full-verification-baseline.md)
records the whole root build, the complete current list of 219 passed
smoke files (baseline run plus current additions and affected rechecks),
2,468 named axiom checks without `sorryAx`, and all 211 snapshot hashes.
This is a build/regression result, not an unconditional proof of the
remaining standard complexity premises.

## Remaining work

1. For Proposition 9.2, the fixed binary diagnostic and the entire
   physical write-only reduction are verified from blank tape for
   arbitrary raw inputs. Checkpoint 216 includes malformed syntax and
   numeric fields, exact literal target polarity, all-branch logarithmic
   space, and a polynomial output witness. In Stage 5 the hardness
   proof directly reduces DFA emptiness (not nonemptiness followed by
   a polarity change); the physical reduction has this polarity.
   Checkpoint 240 connects the concrete all-bit loop, canonical
   transition/flag payload, unary footer and blank initialization. The
   resulting canonical explicit-graph-to-DFA writer runs on binary
   tape with an all-prefix logarithmic space bound, unique successful
   output and a polynomial witness. Checkpoints 241–254 replace the
   literal graph by the exact physical query from the original input
   and the source machine's packed state and local instructions.
   Checkpoint 255 connects blank preparation, the guarded physical
   query, both complete payload loops and the footer, preserving the
   configuration metadata at every ordinal. The theorem
   `nonacceptance_to_dfa_emptiness` is a total deterministic standard
   logspace transduction for the complement of every fixed logspace
   recognizer, with no encoded intermediate graph. The new closure
   theorem `proposition_9_2_of_virtual_input` has only two explicit
   standard-model premises: composition of deterministic
   transductions and preservation of logspace recognition under
   their preimages. Membership remains directly verified. Checkpoint 256
   verifies the one-bit replay cursor, both end markers and the affine
   log-space budget for replay and either downstream machine.
   Checkpoint 257 verifies the guarded physical cursor update; the
   physical writer replay and the two downstream links remain open.
   Checkpoint 258 verifies the corresponding physical symbol tag.
   The original tape receives no copy of the virtual output.
   Checkpoint 259 implements a known instruction in either
   protected bank, with both work and input boundary failures.
   Checkpoint 260 connects actual upstream observations, exact ticks,
   the full reset/replay loop, and the final virtual read. The
   downstream control and all-prefix space are linked in checkpoint 261.
   The prepared machine has exact acceptance and exact successful
   output, for deterministic or nondeterministic downstream input.
   Blank startup and the final standard-model translation remain.
2. Keep the historical counterexample to the fixed source's unamended
   Lemma 6.4 separate from the corrected, verified statement on main.

3. Keep the historical counterexample to Lemma 2.4 with rule-only
   trim separate from the revised statement checked against PR #703.
   The revisions to Definition 2.2 and Lemmas 2.4–2.5 were checked in
   the English and Japanese sources; the formalization did not edit them.

4. Corollary 8.1's Stage-5 shared excess calculation, actual one-sided
   implementation, chart and preparation debit, and size of every
   finite weight are verified in checkpoints 222–223. The
   revised local-period, exchange, diagonal batch and appendix
   proofs are checked and connected to their downstream uses in
   checkpoints 224–231; statement-specific details are in the table.
