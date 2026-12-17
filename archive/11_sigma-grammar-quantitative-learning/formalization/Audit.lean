import P11

#print axioms P11.LinearContext.comp
#print axioms P11.LinearContext.respects
#print axioms P11.distribution_congruence
#print axioms P11.Grammar.refine_lang
#print axioms P11.Grammar.finite_refine
#print axioms P11.Grammar.refine_uses
#print axioms P11.ContextModel.filter_substitutable
#print axioms P11.characteristic_exclusion
#print axioms P11.semantic_lock_exclusion
#print axioms P11.output_fibre_exclusion
#print axioms P11.Candidates.reconstruct_finite
#print axioms P11.Candidates.reconstruct_uses
#print axioms P11.reconstruction_sound_mono
#print axioms P11.Witnesses.exact_on_target
#print axioms P11.Grammar.Trace.length_bound
#print axioms P11.Grammar.Trace.accepts_rep
#print axioms P11.SamplePlan.witnessPack
#print axioms P11.SamplePlan.sample_value_bound
#print axioms P11.characteristic_bound
#print axioms P11.Grammar.learningRefinement_lang
#print axioms P11.Grammar.ready_productive
#print axioms P11.Grammar.ready_reachable
#print axioms P11.representativeThickness_le_derivationCap
#print axioms P11.Grammar.characteristic_bound_original
#print axioms P11.TextLearner.Machine.txtEx
#print axioms P11.TextLearner.Machine.locking_bound
#print axioms P11.CoverFamily.sample_covered
#print axioms P11.CoverFamily.textLearner_of_membership
#print axioms P11.Saturation.chart_spec
#print axioms P11.Saturation.accepts_spec
#print axioms P11.Grammar.ChartInput.chart_derives
#print axioms P11.Grammar.ChartInput.chart_complete
#print axioms P11.Grammar.ChartInput.run_correct
#print axioms P11.CoverFamily.FiniteCharts.textLearner
#print axioms P11.Grammar.FinitePresentation.compile_correct
#print axioms P11.GroundTrees.mem_subtrees
#print axioms P11.GroundTrees.accepts_tree
#print axioms P11.FiniteQuotient.connected_correct
#print axioms P11.Candidates.decideNonterm
#print axioms P11.Candidates.Enumeration.ruleList_complete
#print axioms P11.Candidates.Enumeration.shared_spec
#print axioms P11.CoverFamily.ExecutableCovers.cellEq
#print axioms P11.CoverFamily.ExecutableCovers.textLearner
#print axioms P11.Grammar.FinitePresentation.tuples_count_le
#print axioms P11.GroundTrees.positions_spec
#print axioms P11.GroundTrees.at_replace_separate
#print axioms P11.GroundTrees.separated_cuts_succeed
#print axioms P11.GroundTrees.mem_contextCover
#print axioms P11.GroundTrees.contextCover_count
#print axioms P11.GroundTrees.OneHole.split_spec
#print axioms P11.GroundTrees.OneHole.recovered_in_cover
#print axioms P11.GroundTrees.MarkerSearch.mem_allocations
#print axioms P11.GroundTrees.MarkerSearch.allocations_count
#print axioms P11.GroundTrees.MarkerSearch.markers_count_le
#print axioms P11.GroundTrees.contextCover_node_bound
#print axioms P11.GroundTrees.hasRank_spec
#print axioms P11.GroundTrees.rankCover_bound
#print axioms P11.GroundTrees.MarkerDecoder.parse_iff
#print axioms P11.GroundTrees.MarkerDecoder.skeleton_hole_labels
#print axioms P11.GroundTrees.MarkerDecoder.instantiate_skeleton
#print axioms P11.GroundTrees.MarkerDecoder.valid_profile_spec
#print axioms P11.GroundTrees.MarkerDecoder.decode_spec
#print axioms P11.GroundTrees.MarkerDecoder.decoded_expansion
#print axioms P11.GroundTrees.MarkerDecoder.overlay_preserves
#print axioms P11.GroundTrees.MarkerDecoder.recoveredTemplates_spec
#print axioms P11.GroundTrees.MarkerDecoder.recoveredTemplates_sound
#print axioms P11.GroundTrees.MarkerDecoder.recoveredTemplates_count
#print axioms P11.GroundTrees.MarkerDecoder.inspect_reflect
#print axioms P11.GroundTrees.MarkerDecoder.recoveredTemplates_verified
#print axioms P11.GroundTrees.MarkerDecoder.mem_profiles
#print axioms P11.GroundTrees.MarkerDecoder.recoveredAtBounds_iff
#print axioms P11.GroundTrees.MarkerDecoder.recoveredAtBounds_count
#print axioms P11.GroundTrees.MarkerDecoder.record_address
#print axioms P11.GroundTrees.MarkerDecoder.overlay_record
#print axioms P11.GroundTrees.MarkerDecoder.encoded_record_is_allocation
#print axioms P11.GroundTrees.MarkerDecoder.recoveredTemplates_complete
#print axioms P11.GroundTrees.MarkerDecoder.recoveredTemplates_exact
#print axioms P11.GroundTrees.MarkerDecoder.recoveredAtBounds_exact
#print axioms P11.GroundTrees.contextCover_result_count
#print axioms P11.GroundTrees.MarkerDecoder.searchCuts_exact
#print axioms P11.GroundTrees.MarkerDecoder.searchCuts_count
#print axioms P11.GroundTrees.MarkerDecoder.detachArgs_eq
#print axioms P11.GroundTrees.MarkerDecoder.operand_rank
#print axioms P11.GroundTrees.MarkerDecoder.operand_profile
#print axioms P11.GroundTrees.MarkerDecoder.evaluate_detach
#print axioms P11.GroundTrees.MarkerDecoder.rankedOperand_value
#print axioms P11.GroundTrees.MarkerDecoder.evaluate_sorted
#print axioms P11.GroundTrees.MarkerDecoder.RankedOp.encodes_recovered
#print axioms P11.GroundTrees.MarkerDecoder.derives_of_marker
#print axioms P11.GroundTrees.MarkerDecoder.ground_identity
#print axioms P11.GroundTrees.MarkerDecoder.instantiate_closed
#print axioms P11.GroundTrees.MarkerDecoder.plugOne_spec
#print axioms P11.GroundTrees.MarkerDecoder.RankedOp.searchApplication_spec
#print axioms P11.GroundTrees.MarkerDecoder.RankedOp.searchApplication_count
#print axioms P11.GroundTrees.MarkerDecoder.readBody_sound
#print axioms P11.GroundTrees.MarkerDecoder.readBody_of_rank
#print axioms P11.GroundTrees.MarkerDecoder.readBody_bijective
#print axioms P11.GroundTrees.MarkerDecoder.inline_evaluates
#print axioms P11.GroundTrees.MarkerDecoder.inline_total
#print axioms P11.GroundTrees.MarkerDecoder.compile_source
#print axioms P11.GroundTrees.MarkerDecoder.lookup_perm
#print axioms P11.GroundTrees.MarkerDecoder.inline_normal
#print axioms P11.GroundTrees.MarkerDecoder.inline_uses_env
#print axioms P11.GroundTrees.MarkerDecoder.RankedOp.searchNormalized_spec
#print axioms P11.GroundTrees.MarkerDecoder.RankedOp.source_application_recovered
#print axioms P11.GroundTrees.Fragment.trans
#print axioms P11.GroundTrees.MarkerDecoder.operand_fragment
#print axioms P11.GroundTrees.fragmentChoices_exact
#print axioms P11.GroundTrees.MarkerDecoder.RankedOp.input_fragment
#print axioms P11.GroundTrees.MarkerDecoder.GrammarSources.compile_source_grammar
#print axioms P11.GroundTrees.contextCover_fragment
#print axioms P11.GroundTrees.replay_prunes
#print axioms P11.GroundTrees.prunes_in_contextCuts
#print axioms P11.GroundTrees.MarkerDecoder.rankedAddressChoices_exact
#print axioms P11.GroundTrees.MarkerDecoder.GrammarSources.compile_address_grammar
#print axioms P11.Saturation.countClose_spec
#print axioms P11.GroundTrees.MarkerDecoder.address_chart_budgets
#print axioms P11.CoverFamily.LocalLists.complete
#print axioms P11.CoverFamily.LocalLists.enumeration
#print axioms P11.GroundTrees.sampleCode_injective
#print axioms P11.GroundTrees.MarkerDecoder.RankedSources.context_fragment
#print axioms P11.GroundTrees.MarkerDecoder.SemanticDecoder.extract_complete
#print axioms P11.GroundTrees.MarkerDecoder.SemanticDecoder.compiled_reconstruction_correct
#print axioms P11.GroundTrees.MarkerDecoder.UnarySource.recover
#print axioms P11.GroundTrees.MarkerDecoder.SemanticDecoder.adequate_of_unary_sources
#print axioms P11.GroundTrees.MarkerDecoder.SemanticDecoder.compiled_textLearner
#print axioms P11.GroundTrees.MarkerDecoder.alphabet_fragment
#print axioms P11.GroundTrees.MarkerDecoder.legalChoices_exact
#print axioms P11.GroundTrees.MarkerDecoder.legalChoices_count
#print axioms P11.GroundTrees.MarkerDecoder.legalPlugOne
#print axioms P11.GroundTrees.MarkerDecoder.LegalUnarySource.recover
#print axioms P11.GroundTrees.MarkerDecoder.call_requires_legal
#print axioms P11.GroundTrees.MarkerDecoder.SemanticDecoder.sample_budgets
#print axioms P11.GroundTrees.MarkerDecoder.LegalOp.ready_of_shape
#print axioms P11.GroundTrees.MarkerDecoder.LegalOp.Source.input_fragment
#print axioms P11.GroundTrees.MarkerDecoder.legalChart_correct
#print axioms P11.typedCap_exists
#print axioms P11.typedThickness_mono
#print axioms P11.GroundTrees.MarkerDecoder.groundFill_spec
#print axioms P11.GroundTrees.MarkerDecoder.evaluate_instantiated
#print axioms P11.GroundTrees.MarkerDecoder.terminal_lift_minimal
#print axioms P11.GroundTrees.MarkerDecoder.terminal_lift_factor
#print axioms P11.GroundTrees.MarkerDecoder.terminal_lift_thickness
#print axioms P11.GroundTrees.MarkerDecoder.instantiate_fusion
#print axioms P11.GroundTrees.MarkerDecoder.composeFill_assoc
#print axioms P11.GroundTrees.MarkerDecoder.frozen_same_on_all_successes
#print axioms P11.GroundTrees.MarkerDecoder.paste_preserves_profile
#print axioms P11.GroundTrees.MarkerDecoder.substCallArgs
#print axioms P11.GroundTrees.MarkerDecoder.eval_substOuter
#print axioms P11.GroundTrees.MarkerDecoder.inlineSymbolic_eval
#print axioms P11.GroundTrees.MarkerDecoder.inline_ready
#print axioms P11.GroundTrees.MarkerDecoder.identitySource_correct
#print axioms P11.GroundTrees.MarkerDecoder.linear_flatten_eval
#print axioms P11.GroundTrees.MarkerDecoder.evaluated_params
#print axioms P11.GroundTrees.MarkerDecoder.subst_uses_each_arg
#print axioms P11.GroundTrees.MarkerDecoder.inline_count
#print axioms P11.GroundTrees.MarkerDecoder.linear_flatten_unary
#print axioms P11.GroundTrees.MarkerDecoder.linear_context_recovered
#print axioms P11.TextLearner.Machine.locking_repeat_cost
#print axioms P11.TextLearner.Machine.locking_min_cost
#print axioms P11.CoverFamily.ExecutableCovers.textLearner_min_cost
#print axioms P11.GroundTrees.RankZeroDAG.Program.inventory_bound
#print axioms P11.GroundTrees.RankZeroDAG.observation_bound
#print axioms P11.GroundTrees.RankZeroDAG.productive_program
#print axioms P11.GroundTrees.RankZeroDAG.trace_program
#print axioms P11.GroundTrees.RankZeroDAG.characteristic_dag_original
#print axioms P11.GroundTrees.RankZeroDAG.locking_dag_original
#print axioms P11.Grammar.eraseRule_injective
#print axioms P11.Grammar.ready_nonterm_card_le
#print axioms P11.Grammar.ready_rule_card_le

#print axioms P11.FixedTyping.commute_iff_common_power
#print axioms P11.FixedTyping.idempotent_images_eq_of_commute
#print axioms P11.FixedTyping.idempotent_eq_of_absorption
#print axioms P11.FixedTyping.prefixSplice_preserves_product
#print axioms P11.FixedTyping.exists_prefixSplice_preserving_product
#print axioms P11.FixedTyping.RectangularIdeal.insert_neutral
#print axioms P11.FixedTyping.RectangularIdeal.existsUnique_extend
#print axioms P11.FixedTyping.eq_zero_of_mul_absorbs_nilpotent
#print axioms P11.FixedTyping.prod_eq_zero_of_long_nilpotent

#print axioms P11.FixedTyping.exists_pos_idempotent_pow
#print axioms P11.FixedTyping.corner_interleaved_mem_ideal

#print axioms P11.FixedTyping.MinimalIdeal.allUnits_corner_iff
#print axioms P11.FixedTyping.aligned_power_in_fibre
#print axioms P11.FixedTyping.guardedValue_nonunit
#print axioms P11.FixedTyping.guardedRaw_mem_minimal
#print axioms P11.FixedTyping.MinimalIdeal.exists_neutral_anchored_interval

#print axioms P11.FixedTyping.witnessedCommute_gcd
#print axioms P11.FixedTyping.WordDist.pure_gap_collapse
#print axioms P11.FixedTyping.letter_period_of_word_period
#print axioms P11.FixedTyping.period_set
#print axioms P11.FixedTyping.accepted_iff_period

#print axioms P11.FixedTyping.isolated_mixed_mem_minimal
#print axioms P11.FixedTyping.MinimalIdeal.exists_of_finite
#print axioms P11.FixedTyping.MinimalIdeal.card_units_corner

#print axioms P11.FixedTyping.BinaryCFG.Plan.replay_yield
#print axioms P11.FixedTyping.BinaryCFG.Plan.fringe_bound
#print axioms P11.FixedTyping.BinaryCFG.Mark.compile_original
#print axioms P11.FixedTyping.BinaryCFG.Mark.compile_selected
#print axioms P11.FixedTyping.BinaryCFG.Mark.gap_short_bound

#print axioms P11.FixedTyping.BinaryCFG.ParseContext.plug_yield
#print axioms P11.FixedTyping.wordSubst_extendTyping
#print axioms P11.FixedTyping.BinaryCFG.Plan.neutral_interval_same_distribution
#print axioms P11.FixedTyping.BinaryCFG.Mark.exists_short_code

#print axioms P11.FixedTyping.BinaryCFG.ParseContext.best_focus
#print axioms P11.FixedTyping.BinaryCFG.Parse.PureBest.height_le_card
#print axioms P11.FixedTyping.BinaryCFG.Parse.seedCount_density
#print axioms P11.FixedTyping.BinaryCFG.Parse.no_super_layer_bound
#print axioms P11.FixedTyping.BinaryCFG.Parse.exists_minimal_marks
#print axioms P11.FixedTyping.BinaryCFG.Parse.base_seed_alternative

#print axioms P11.FixedTyping.exists_uniform_semigroup_power
#print axioms P11.FixedTyping.BinaryCFG.Mark.replaceFirst_type
#print axioms P11.FixedTyping.BinaryCFG.Mark.exists_amplified_seed
#print axioms P11.FixedTyping.BinaryCFG.Plan.replaySeeds_yield

#print axioms P11.FixedTyping.BinaryCFG.Layout.alternate_guards
#print axioms P11.FixedTyping.BinaryCFG.Parse.exists_macro_seed
#print axioms P11.FixedTyping.BinaryCFG.Parse.exists_super_seed

#print axioms P11.FixedTyping.BinaryCFG.Mark.selected_keep
#print axioms P11.FixedTyping.BinaryCFG.Parse.exists_dense_shared_sentinels

#print axioms P11.FixedTyping.BinaryCFG.Guards.length_bound
#print axioms P11.FixedTyping.BinaryCFG.Mark.retain_pair
#print axioms P11.FixedTyping.BinaryCFG.Plan.two_sentinel_identities
#print axioms P11.FixedTyping.BinaryCFG.SharedSentinels.pair_witnesses

#print axioms P11.FixedTyping.BinaryCFG.Mark.compile_locations
#print axioms P11.FixedTyping.BinaryCFG.Mark.retain_located_pair
#print axioms P11.FixedTyping.BinaryCFG.SharedSentinels.spacing_witnesses
#print axioms P11.FixedTyping.canonical_identities
#print axioms P11.FixedTyping.canonical_shift
#print axioms P11.FixedTyping.canonical_acceptance_test
#print axioms P11.FixedTyping.shorten_pure_power

#print axioms P11.FixedTyping.BinaryCFG.Plan.first_seed_witness
#print axioms P11.FixedTyping.BinaryCFG.SharedSentinels.canonical_window

#print axioms P11.FixedTyping.Grid.count_bad_levels
#print axioms P11.FixedTyping.Grid.good_separated_starts
#print axioms P11.FixedTyping.BinaryCFG.SharedSentinels.good_mark_subset
#print axioms P11.FixedTyping.BinaryCFG.SharedSentinels.bad_level_bound
#print axioms P11.FixedTyping.CodePiece.normalize
#print axioms P11.FixedTyping.CodePiece.permutations_accepted

#print axioms P11.FixedTyping.CodeWeights.superincreasing_of_ratio
#print axioms P11.FixedTyping.CodeWeights.selectedSum_injective
#print axioms P11.FixedTyping.CodeWeights.equal_of_small_congruent

#print axioms P11.FixedTyping.BinaryCFG.interval_weight_is_distance
#print axioms P11.FixedTyping.BinaryCFG.Layout.interval_weight_mem
#print axioms P11.FixedTyping.BinaryCFG.SharedSentinels.exists_scale_code
#print axioms P11.FixedTyping.BinaryCFG.SharedSentinels.exists_codes_at_good_scales

#print axioms P11.FixedTyping.CodePiece.greedy_spec
#print axioms P11.FixedTyping.CodePiece.exists_greedy_filler
#print axioms P11.FixedTyping.Grid.consecutive_gap
#print axioms P11.FixedTyping.Grid.exists_grid_filler

#print axioms P11.FixedTyping.BinaryCFG.SharedSentinels.exists_filled_permutations
#print axioms P11.FixedTyping.BinaryCFG.Parse.balanced_interchange_cut
#print axioms P11.FixedTyping.BinaryCFG.SharedSentinels.exists_cover_and_bad_bound
#print axioms P11.FixedTyping.Grid.padding_polynomial_bound
#print axioms P11.FixedTyping.Grid.select_interval_parity
#print axioms P11.FixedTyping.Grid.parity_values_superincreasing
#print axioms P11.FixedTyping.BinaryCFG.CanonicalWindow.inside_masks_agree

#print axioms P11.FixedTyping.Interchange.blockArrangements_card
#print axioms P11.FixedTyping.Interchange.factorial_record_capacity
#print axioms P11.FixedTyping.Interchange.record_count
#print axioms P11.FixedTyping.Interchange.quarter_choose_exponential

#print axioms P11.FixedTyping.Interchange.Literal.Span.splice
#print axioms P11.FixedTyping.Interchange.Literal.Span.count
#print axioms P11.FixedTyping.Interchange.Literal.GrammarCut.Data.exchange
#print axioms P11.FixedTyping.Interchange.Literal.GrammarCut.exists_balanced
#print axioms P11.FixedTyping.Interchange.Literal.GrammarCut.inside_perm
#print axioms P11.FixedTyping.Interchange.Literal.GrammarCut.interchange_bound
#print axioms P11.FixedTyping.BinaryCFG.SharedSentinels.retained_interchange_bound
#print axioms P11.FixedTyping.Grid.eliminate_eligible_scales
#print axioms P11.FixedTyping.BinaryCFG.CanonicalWindow.residue_unique
#print axioms P11.FixedTyping.BinaryCFG.SharedSentinels.representative_from_shared_sentinels
#print axioms P11.FixedTyping.BinaryCFG.ParseContext.exists_short_reaching
#print axioms P11.FixedTyping.BinaryCFG.many_sentinels
#print axioms P11.FixedTyping.BinaryCFG.isolated_representative

#print axioms P11.FixedTyping.LetterTransducer.Product.nonempty_output_iff
#print axioms P11.FixedTyping.LetterTransducer.Product.term_rule_bound
#print axioms P11.FixedTyping.LetterTransducer.Product.unit_rule_bound
#print axioms P11.FixedTyping.LetterTransducer.Product.fork_rule_bound
#print axioms P11.FixedTyping.AlignedBlocks.state_card_bound
#print axioms P11.FixedTyping.AlignedBlocks.slice_language
#print axioms P11.FixedTyping.AlignedBlocks.slice_substitutable
#print axioms P11.FixedTyping.AlignedBlocks.long_cell_iff
#print axioms P11.FixedTyping.BinaryCFG.exists_balanced_saving
#print axioms P11.FixedTyping.BinaryCFG.Mark.shorter_same_residue
#print axioms P11.FixedTyping.AlignedBlocks.shortest_with_ends
#print axioms P11.FixedTyping.AlignedBlocks.frame_long_cell
#print axioms P11.FixedTyping.BinaryCFG.Parse.framed_depth_bound
#print axioms P11.FixedTyping.AlignedBlocks.slice_hasShort
#print axioms P11.FixedTyping.AlignedBlocks.suffix_cell_iff
#print axioms P11.FixedTyping.AlignedBlocks.suffix_hasShort

#print axioms P11.FixedTyping.BinaryCFG.LiteralExtension.Deriv.restore
#print axioms P11.FixedTyping.BinaryCFG.LiteralExtension.language_eq
#print axioms P11.FixedTyping.BinaryCFG.LiteralExtension.PureTable.count_le
#print axioms P11.FixedTyping.BinaryCFG.LiteralExtension.exists_pure_table
#print axioms P11.FixedTyping.BinaryCFG.LiteralExtension.Deriv.Best.height_le
#print axioms P11.FixedTyping.BinaryCFG.LiteralExtension.PureTable.best_pure_length_le
#print axioms P11.FixedTyping.BinaryCFG.LiteralExtension.forest_piece_cover
#print axioms P11.FixedTyping.BinaryCFG.LiteralExtension.inside_piece
#print axioms P11.FixedTyping.BinaryCFG.LiteralExtension.length_le_cuts
#print axioms P11.FixedTyping.BinaryCFG.LiteralExtension.outside_word_representative
#print axioms P11.FixedTyping.AlignedBlocks.exists_common_width
#print axioms P11.FixedTyping.AlignedBlocks.pureFibre_of_aligned
#print axioms P11.FixedTyping.guarded_with_ambient_typing
#print axioms P11.FixedTyping.AlignedBlocks.outside_letter_guard
#print axioms P11.FixedTyping.BinaryCFG.trimReach_lang
#print axioms P11.FixedTyping.BinaryCFG.trimReach_reachable
#print axioms P11.FixedTyping.AlignedBlocks.aligned_outside_representative
#print axioms P11.FixedTyping.AlignedBlocks.aligned_context_ends
#print axioms P11.FixedTyping.AlignedBlocks.slice_to_raw_distribution

#print axioms P11.FixedTyping.LetterTransducer.Product.lift_context
#print axioms P11.FixedTyping.AlignedBlocks.aligned_focus
#print axioms P11.FixedTyping.BinaryCFG.LiteralSuffix.sound
#print axioms P11.FixedTyping.BinaryCFG.LiteralSuffix.complete
#print axioms P11.FixedTyping.AlignedBlocks.SuffixAugment.language_eq
#print axioms P11.FixedTyping.AlignedBlocks.SuffixAugment.expose
#print axioms P11.FixedTyping.AlignedBlocks.SuffixAugment.hasShort
#print axioms P11.FixedTyping.AlignedBlocks.raw_outside_of_slice_bound
#print axioms P11.FixedTyping.AlignedBlocks.slice_rep_bound
#print axioms P11.FixedTyping.AlignedBlocks.raw_outside_representative

#print axioms P11.FixedTyping.finite_left_stable
#print axioms P11.FixedTyping.MinimalIdeal.common_right_anchor
#print axioms P11.FixedTyping.MinimumAnchorSplice.exists_neutral_interval
#print axioms P11.FixedTyping.MinimumAnchorWords.word_shorten
#print axioms P11.FixedTyping.MinimumAnchorWords.fragments_shorten
#print axioms P11.FixedTyping.BinaryCFG.LiteralExtension.Deriv.frontier_replay
#print axioms P11.FixedTyping.BinaryCFG.LiteralExtension.Deriv.best_width
#print axioms P11.FixedTyping.BinaryCFG.LiteralExtension.Deriv.length_of_bounded_frontiers
#print axioms P11.FixedTyping.BinaryCFG.LiteralExtension.minimum_reduction
#print axioms P11.FixedTyping.AlignedBlocks.exists_uniform_idempotent_exponent
#print axioms P11.FixedTyping.AlignedBlocks.all_type_representatives_fixed_typing

#print axioms P11.FixedTyping.exists_idempotent_interval
#print axioms P11.FixedTyping.BinaryCFG.LiteralExtension.outside_pieceCover_of_pureFibre
#print axioms P11.FixedTyping.AlignedBlocks.all_type_representatives_of_bad_fibres
#print axioms P11.FixedTyping.AlignedBlocks.allTypesCost_polynomial
#print axioms P11.FixedTyping.AlignedBlocks.polynomial_representatives_of_bad_fibres

#print axioms P11.FixedTyping.MinimalIdeal.transient_idempotent
#print axioms P11.FixedTyping.no_return_through_proper_idempotent
#print axioms P11.FixedTyping.FibreCondition.idempotent_unique
#print axioms P11.FixedTyping.FibreCondition.local_product_mem_minimal
#print axioms P11.FixedTyping.exists_onto_typing_not_fibreCondition
#print axioms P11.FixedTyping.localGroup_iff_every_finite_typing
#print axioms P11.FixedTyping.LabelledGraph.pair_returns_iff_internalBranch
#print axioms P11.FixedTyping.ReadingAction.transient_iff_fixed_merge
#print axioms P11.FixedTyping.ReadingAction.pair_returns_implies_not_fibreCondition
#print axioms P11.FixedTyping.ReadingAction.fibreCondition_failure_iff_pair_branch

#print axioms P11.FixedTyping.NullableBinaryCFG.positive_yield_iff
#print axioms P11.FixedTyping.NullableBinaryCFG.positive_dist_iff
#print axioms P11.FixedTyping.NullableBinaryCFG.Context.toPositive
#print axioms P11.FixedTyping.NullableBinaryCFG.positive_hasShort
#print axioms P11.FixedTyping.NullableBinaryCFG.polynomial_representatives
#print axioms P11.FixedTyping.NullableBinaryCFG.RuleTable.nullableTable_spec
#print axioms P11.FixedTyping.NullableBinaryCFG.RuleTable.positiveCFG_eq
#print axioms P11.FixedTyping.NullableBinaryCFG.RuleTable.positiveSize_bound
#print axioms P11.FixedTyping.DirectWordRec.word_soundness_and_coverage
#print axioms P11.FixedTyping.DirectWordRec.monotonicity
#print axioms P11.FixedTyping.DirectWordRec.finite_labels

#print axioms P11.FixedTyping.NullableBinaryCFG.typed_lang
#print axioms P11.FixedTyping.NullableBinaryCFG.retained_lang
#print axioms P11.FixedTyping.NullableBinaryCFG.retained_trail
#print axioms P11.FixedTyping.NullableBinaryCFG.Forest.reference_reuses
#print axioms P11.FixedTyping.NullableBinaryCFG.characteristic_sample_word
#print axioms P11.FixedTyping.NullableBinaryCFG.polynomial_repThickness
#print axioms P11.FixedTyping.DirectWordRec.wordMachine_txtEx
#print axioms P11.FixedTyping.DirectWordRec.wordMachine_cheapest_lock
#print axioms P11.FixedTyping.DirectWordRec.wordMachine_evidence
#print axioms P11.FixedTyping.NullableBinaryCFG.filterOutput_lang
#print axioms P11.FixedTyping.NullableBinaryCFG.filterOutput_positiveSubst
#print axioms P11.FixedTyping.NullableBinaryCFG.fibre_characteristic_exclusion
#print axioms P11.FixedTyping.NullableBinaryCFG.fibre_lock_exclusion

#print axioms P11.FixedTyping.NullableBinaryCFG.Production.withChildTypes_injective
#print axioms P11.FixedTyping.NullableBinaryCFG.refinement_rule_count
#print axioms P11.FixedTyping.NullableBinaryCFG.retained_table_counts
#print axioms P11.FixedTyping.NullableBinaryCFG.polynomial_word_evidence

#print axioms P11.FixedTyping.LowerSourceParser.undo_next
#print axioms P11.FixedTyping.LowerSourceParser.run_injective_on_shape
#print axioms P11.FixedTyping.LowerSourceParser.Word.action_on_shape
#print axioms P11.FixedTyping.LowerSourceParser.task_progress
#print axioms P11.FixedTyping.LowerSourceParser.source_language
#print axioms P11.FixedTyping.LowerSourceParser.common_endpoints
#print axioms P11.FixedTyping.LowerSourceParser.reachable_word_factors
#print axioms P11.FixedTyping.LowerSourceParser.substitution
#print axioms P11.FixedTyping.LowerSourceParser.fullWord_length

#print axioms P11.FixedTyping.LowerCodeWords.long_blocks
#print axioms P11.FixedTyping.LowerCodeWords.rotation_rigid
#print axioms P11.FixedTyping.LowerCodeWords.phase_rigid
#print axioms P11.FixedTyping.LowerCodeWords.code_injective
#print axioms P11.FixedTyping.LowerCodePositions.token_interval_iff
#print axioms P11.FixedTyping.LowerCodePositions.cut_length
#print axioms P11.FixedTyping.LowerCodePositions.full_block_overlap
#print axioms P11.FixedTyping.LowerMarkerSync.marker_start_unique
#print axioms P11.FixedTyping.LowerEncodedMarkers.actual_marker_start
#print axioms P11.FixedTyping.LowerEncodedMarkers.equal_factor_start_residue
#print axioms P11.FixedTyping.LowerTokenRecovery.prefix_recovers_token
#print axioms P11.FixedTyping.LowerTokenRecovery.suffix_recovers_token
#print axioms P11.FixedTyping.LowerTokenRecovery.code_value
#print axioms P11.FixedTyping.LowerTokenRecovery.encode_value

#print axioms P11.FixedTyping.LowerTokenLists.aligned_token_value
#print axioms P11.FixedTyping.LowerTokenLists.token_trace_invariance
#print axioms P11.FixedTyping.LowerTokenLists.prefix_tokens_agree
#print axioms P11.FixedTyping.LowerTokenLists.suffix_tokens_agree
#print axioms P11.FixedTyping.LowerTokenLists.partition_tokens
#print axioms P11.FixedTyping.LowerTokenLists.equal_middle_tokens_force_source_equality
#print axioms P11.FixedTyping.LowerTokenLists.consecutive_tokens_of_varied
#print axioms P11.FixedTyping.LowerTokenLists.varied_middle_tokens_invariant
#print axioms P11.FixedTyping.LowerLogicalExchange.source_replacement

#print axioms P11.FixedTyping.LowerPhysicalCuts.layout_of_two_tokens
#print axioms P11.FixedTyping.LowerPhysicalCuts.Layout.right_phase_eq
#print axioms P11.FixedTyping.LowerPhysicalCuts.Layout.glue
#print axioms P11.FixedTyping.LowerPhysicalExchange.literal_replacement
#print axioms P11.FixedTyping.LowerPhysicalExchange.encodedLang_substitutable

#print axioms P11.FixedTyping.LowerWitnessGrammar.all_lang
#print axioms P11.FixedTyping.LowerWitnessGrammar.required_lang
#print axioms P11.FixedTyping.LowerWitnessGrammar.presentation_bound
#print axioms P11.FixedTyping.LowerWitnessGrammar.thickness_bound
#print axioms P11.FixedTyping.LowerEvidenceWitness.CodeCertificate.singleton_deletion
#print axioms P11.FixedTyping.LowerEvidenceWitness.CodeCertificate.grammar_bounds
#print axioms P11.FixedTyping.LowerEvidenceWitness.CodeCertificate.char_forced
#print axioms P11.FixedTyping.LowerEvidenceWitness.CodeCertificate.lock_forced
#print axioms P11.FixedTyping.LowerEvidenceWitness.fixed_alphabet_lower_bound
#print axioms P11.FixedTyping.LowerEvidenceWitness.failure_of_F_certificate
#print axioms P11.FixedTyping.LowerEvidenceWitness.CodeCertificate.full_type_representative

#print axioms P11.FixedTyping.GeneralCFG.binary_old_yield
#print axioms P11.FixedTyping.GeneralCFG.binary_lang
#print axioms P11.FixedTyping.GeneralCFG.binary_size_bound
#print axioms P11.FixedTyping.GeneralCFG.binary_hasShort
#print axioms P11.FixedTyping.GeneralCFG.polynomial_general_word_evidence

#print axioms P11.FixedTyping.LowerWitnessGrammar.general_lang
#print axioms P11.FixedTyping.LowerWitnessGrammar.general_thickness
#print axioms P11.FixedTyping.LowerWitnessGrammar.general_size
#print axioms P11.FixedTyping.LowerEvidenceWitness.CodeCertificate.bin_rep_lower
#print axioms P11.FixedTyping.LowerEvidenceWitness.not_F_binary_rep_obstruction
#print axioms P11.FixedTyping.LowerEvidenceWitness.not_F_no_uniform_characteristic
#print axioms P11.FixedTyping.NullableBinaryCFG.fibreCondition_iff_polynomial_binary_representatives
#print axioms P11.FixedTyping.commutative_fibre_classification
#print axioms P11.FixedTyping.localGroup_iff_every_finite_typing_polynomial
#print axioms P11.FixedTyping.exists_onto_typing_without_polynomial_evidence

#print axioms P11.FixedTyping.GeneralCFG.PositivePath.short
#print axioms P11.FixedTyping.GeneralCFG.short_nonempty
#print axioms P11.FixedTyping.GeneralCFG.short_nonempty_list
#print axioms P11.FixedTyping.GeneralCFG.binary_positive_hasShort
#print axioms P11.FixedTyping.GeneralCFG.retained_positive_lang
#print axioms P11.FixedTyping.GeneralCFG.normalized_size_and_thickness
#print axioms P11.FixedTyping.GeneralCFG.single_slice_cubic
#print axioms P11.FixedTyping.NullableBinaryCFG.wordEvidence_degree_add_two

#print axioms P11.FixedTyping.AlignedBlocks.short_run_from_empty_buffer_silent
#print axioms P11.FixedTyping.AlignedBlocks.aligned_focus_with_remainder
#print axioms P11.FixedTyping.AlignedBlocks.raw_outside_of_direct_slice_bound
#print axioms P11.FixedTyping.AlignedBlocks.direct_all_type_representatives_fixed_typing
#print axioms P11.FixedTyping.AlignedBlocks.directAllTypesCost_polynomial

#print axioms P11.FixedTyping.Grid.padding_log_bound
#print axioms P11.FixedTyping.Grid.eliminate_eligible_scales_log
#print axioms P11.FixedTyping.BinaryCFG.many_sentinels_log
#print axioms P11.FixedTyping.BinaryCFG.manySentinelCostLog_degree
#print axioms P11.FixedTyping.AlignedBlocks.log_all_type_representatives_fixed_typing
#print axioms P11.FixedTyping.AlignedBlocks.logAllTypesCost_degree
#print axioms P11.FixedTyping.GeneralCFG.representative_degree_from_general
#print axioms P11.FixedTyping.GeneralCFG.explicit_word_evidence_degree

#print axioms P11.FixedTyping.NullableBinaryCFG.RuleTable.acceptsWord_spec
#print axioms P11.FixedTyping.NullableBinaryCFG.RuleTable.spanClauses_card
#print axioms P11.FixedTyping.NullableBinaryCFG.RuleTable.spanCells_card

#print axioms P11.FixedTyping.DirectWordRec.observations_spec
#print axioms P11.FixedTyping.DirectWordRec.related_spec
#print axioms P11.FixedTyping.DirectWordRec.wordTable_yield_iff_of_equiv
#print axioms P11.FixedTyping.DirectWordRec.wordTable_lang
#print axioms P11.FixedTyping.DirectWordRec.accepts_spec
#print axioms P11.FixedTyping.DirectWordRec.executableMachine_txtEx
#print axioms P11.FixedTyping.DirectWordRec.executableMachine_cheapest_lock
#print axioms P11.FixedTyping.DirectWordRec.wordMembership_inventory
#print axioms P11.Saturation.chartVisits_bound
#print axioms P11.FixedTyping.DirectWordRec.updateClauseVisits_bound
#print axioms P11.FixedTyping.GeneralCFG.executable_word_evidence_degree

#print axioms P11.FixedTyping.DirectWordRec.tableTyping_eq_extend
#print axioms P11.FixedTyping.DirectWordRec.multiplyLetters_spec
#print axioms P11.FixedTyping.DirectWordRec.candidateTypeMultiplications
#print axioms P11.FixedTyping.DirectWordRec.machineFromLetterTypes_eq
#print axioms P11.FixedTyping.GeneralCFG.evidence_degree_for_letter_types

#print axioms P11.WordWork.eqWord_spec
#print axioms P11.WordWork.eqWord_steps
#print axioms P11.WordWork.Chart.solve_spec
#print axioms P11.WordWork.Chart.solve_steps
#print axioms P11.WordWork.Factors.occurrences_mem
#print axioms P11.WordWork.Factors.occurrences_bounds

#print axioms P11.WordWork.Factors.compile_unit
#print axioms P11.WordWork.Factors.compile_bounds
#print axioms P11.WordWork.Factors.compile_lang
#print axioms P11.WordWork.Span.combined_mem
#print axioms P11.WordWork.Span.accept_spec
#print axioms P11.WordWork.Span.query_spec

#print axioms P11.WordWork.Span.prepare_bounds
#print axioms P11.WordWork.Update.query_steps
#print axioms P11.WordWork.Update.tick_correct
#print axioms P11.WordWork.Update.run_correct
#print axioms P11.WordWork.Update.tickWithGrammar_lang
#print axioms P11.WordWork.Update.prefix_steps_with_grammar

#print axioms P11.FixedTyping.Cayley.exists_centralizer_root
#print axioms P11.FixedTyping.Cayley.exists_simple
#print axioms P11.FixedTyping.Cayley.tests_iff_commutes
#print axioms P11.FixedTyping.Cayley.short_noncommuting_pair
#print axioms P11.FixedTyping.Cayley.short_failure_certificate
#print axioms P11.FixedTyping.Cayley.settle_sound
#print axioms P11.FixedTyping.Cayley.settle_complete
#print axioms P11.FixedTyping.Cayley.settle_steps
#print axioms P11.FixedTyping.Cayley.tableProduct_in_minimal
#print axioms P11.FixedTyping.Cayley.belongsToPrincipal_spec
#print axioms P11.FixedTyping.Cayley.checkAlong_spec
#print axioms P11.FixedTyping.Cayley.tableDecision_letter_input
#print axioms P11.FixedTyping.Cayley.tableDecision_polynomial

#print axioms P11.FixedTyping.GeneralCFG.Forest.exists_of_parse
#print axioms P11.FixedTyping.GeneralCFG.Forest.LexBest.noRepeatedKey
#print axioms P11.FixedTyping.GeneralCFG.Forest.contract_at
#print axioms P11.FixedTyping.GeneralCFG.Parse.restoreRepresentatives
#print axioms P11.FixedTyping.GeneralCFG.adding_representatives

#print axioms P11.FixedTyping.LabelledGraph.branch_iff_short
#print axioms P11.FixedTyping.LabelledGraph.Generated.failure_iff_short
#print axioms P11.FixedTyping.LabelledGraph.DagReduction.card_state
#print axioms P11.FixedTyping.LabelledGraph.DagReduction.card_label
#print axioms P11.FixedTyping.LabelledGraph.DagReduction.reach_iff_branch
#print axioms P11.FixedTyping.LabelledGraph.DagReduction.reach_iff_failure

#print axioms P11.GraphDFS.Run.exists_on
#print axioms P11.GraphDFS.Run.reachable
#print axioms P11.GraphDFS.Run.cost_bound
#print axioms P11.FixedTyping.LabelledGraph.reverseMark_spec
#print axioms P11.FixedTyping.LabelledGraph.reverseMark_cost

#print axioms P11.GraphDFS.Run.cross_component_order
#print axioms P11.GraphDFS.Run.component_blocks
#print axioms P11.GraphDFS.two_pass_components
#print axioms P11.GraphDFS.Blocks.assign_iff
#print axioms P11.GraphDFS.writes_eq

#print axioms P11.FixedTyping.LabelledGraph.reverseRows_arc
#print axioms P11.FixedTyping.LabelledGraph.reverseRows_lengths
#print axioms P11.FixedTyping.LabelledGraph.scanLabels_correct
#print axioms P11.FixedTyping.LabelledGraph.LinearRun.correct
#print axioms P11.FixedTyping.LabelledGraph.LinearRun.work_bound
#print axioms P11.FixedTyping.LabelledGraph.linear_transition_test

#print axioms P11.FixedTyping.LabelledGraph.Stream.verifies_failure
#print axioms P11.FixedTyping.LabelledGraph.Stream.registers_polynomial
#print axioms P11.FixedTyping.LabelledGraph.Stream.Survey.flag_exact
#print axioms P11.FixedTyping.LabelledGraph.Stream.Counts.exact
#print axioms P11.FixedTyping.LabelledGraph.Stream.Counts.counter_le
#print axioms P11.FixedTyping.LabelledGraph.Stream.nonreach_iff_counting
#print axioms P11.FixedTyping.LabelledGraph.Stream.countingRegisters_card

#print axioms P11.FixedTyping.LabelledGraph.Stream.Config.accepts_iff_stream
#print axioms P11.FixedTyping.LabelledGraph.Stream.Config.vertex_bound
#print axioms P11.FixedTyping.LabelledGraph.Stream.Config.enabled_iff
#print axioms P11.FixedTyping.LabelledGraph.Stream.Config.follows_iff
#print axioms P11.FixedTyping.LabelledGraph.Stream.Config.condition_iff_counting

#print axioms P11.FixedTyping.LabelledGraph.exists_branch_rename
#print axioms P11.FixedTyping.LabelledGraph.DagReduction.Table.cell_refines
#print axioms P11.FixedTyping.LabelledGraph.DagReduction.Table.emit_read_local
#print axioms P11.FixedTyping.LabelledGraph.DagReduction.Table.emit_register_bits
#print axioms P11.FixedTyping.LabelledGraph.DagReduction.Table.failure_iff_dag_reach
#print axioms P11.FixedTyping.LabelledGraph.Stream.Config.edge_acyclic
#print axioms P11.FixedTyping.LabelledGraph.Stream.Config.condition_iff_dag_nonreach

#print axioms P11.FixedTyping.LabelledGraph.Stream.Config.seek_spec
#print axioms P11.FixedTyping.LabelledGraph.Stream.Config.config_emit_bits
#print axioms P11.FixedTyping.LabelledGraph.Stream.Config.ordinal_reduces
#print axioms P11.FixedTyping.LabelledGraph.DagReduction.Table.select_matrix
#print axioms P11.FixedTyping.LabelledGraph.DagReduction.Table.emitMatrixAt_cell
#print axioms P11.FixedTyping.LabelledGraph.DagReduction.Table.matrix_emit_bits
#print axioms P11.FixedTyping.LabelledGraph.table_to_dag
#print axioms P11.FixedTyping.LabelledGraph.dag_to_table

#print axioms P11.FixedTyping.Companion.raw_yield_nil_iff
#print axioms P11.FixedTyping.Companion.raw_positive_to_companion
#print axioms P11.FixedTyping.Companion.companion_positive_to_raw
#print axioms P11.FixedTyping.Companion.companion_epsilon_iff
#print axioms P11.FixedTyping.Companion.companion_lang
#print axioms P11.FixedTyping.Companion.characteristic_iff
#print axioms P11.FixedTyping.Companion.encoded_degree
#print axioms P11.FixedTyping.Companion.fibreCondition_iff_raw_budget
#print axioms P11.FixedTyping.Companion.fibreCondition_iff_encoded_budget
#print axioms P11.FixedTyping.Companion.first_repeat_companion_lock

#print axioms P11.Complexity.Layered.iff_finite
#print axioms P11.Complexity.Layered.encoded_iff
#print axioms P11.Complexity.Layered.edgeBit_ordered
#print axioms P11.Complexity.Layered.emit_eq
#print axioms P11.Complexity.Layered.emitter_bit_bound

#print axioms P11.Complexity.WorkTape.ordinal_accepts
#print axioms P11.Complexity.WorkTape.size_bit_bound
#print axioms P11.Complexity.WorkTape.tapeCodec_bit
#print axioms P11.Complexity.WorkTape.tapeCodec_write
#print axioms P11.Complexity.WorkTape.packedOrdinalStep_eq
#print axioms P11.Complexity.WorkTape.fixed_program_emitter_space
#print axioms P11.Complexity.WorkTape.composed_emitter_bits
#print axioms P11.Complexity.WorkTape.accepts_iff_failure
#print axioms P11.Complexity.WorkTape.not_accepts_iff_counting
#print axioms P11.Complexity.WorkTape.machine_counting_bits

#print axioms P11.Complexity.WorkTape.truncate_step
#print axioms P11.Complexity.WorkTape.finite_accepting_replay
#print axioms P11.Complexity.WorkTape.accepts_iff_unbounded_within
#print axioms P11.Complexity.WorkTape.unbounded_iff_exists_limit
#print axioms P11.Complexity.WorkTape.standard_nonacceptance_iff_counting
#print axioms P11.Complexity.WorkTape.uniform_machine_reduction

#print axioms P11.Complexity.IndexedMachine.driver_iff
#print axioms P11.Complexity.IndexedMachine.run_iff_replay
#print axioms P11.FixedTyping.LabelledGraph.Stream.Machine.survey_run_iff
#print axioms P11.FixedTyping.LabelledGraph.Stream.Machine.round_run_iff
#print axioms P11.FixedTyping.LabelledGraph.Stream.Machine.layer_run_exact
#print axioms P11.FixedTyping.LabelledGraph.Stream.Machine.nonreach_run_iff
#print axioms P11.Complexity.WorkTape.not_accepts_iff_machine_run

#print axioms P11.Complexity.IndexedMachine.restrict_forget
#print axioms P11.FixedTyping.LabelledGraph.Stream.Machine.nonreach_safe
#print axioms P11.FixedTyping.LabelledGraph.Stream.Machine.control_roundtrip
#print axioms P11.FixedTyping.LabelledGraph.Stream.Machine.controller_bits
#print axioms P11.FixedTyping.LabelledGraph.Stream.Machine.layout_ordinal_run_iff
#print axioms P11.Complexity.WorkTape.standard_nonacceptance_iff_layout_run
#print axioms P11.Complexity.WorkTape.uniform_counting_controller_bits

#print axioms P11.Complexity.IndexedMachine.Live.length_le
#print axioms P11.Complexity.IndexedMachine.bounded_replay
#print axioms P11.FixedTyping.LabelledGraph.Stream.Machine.layout_ranked
#print axioms P11.FixedTyping.LabelledGraph.Stream.Machine.layout_branch_length
#print axioms P11.FixedTyping.LabelledGraph.Stream.Machine.initialRank_polynomial
#print axioms P11.FixedTyping.LabelledGraph.Stream.Machine.ordinal_nonreach_iff_short_replay

#print axioms P11.Complexity.WorkTape.TwoTrack.pack_put
#print axioms P11.Complexity.WorkTape.TwoTrack.four_steps
#print axioms P11.Complexity.WorkTape.TwoTrack.compile_accepts_iff
#print axioms P11.Complexity.WorkTape.TwoTrack.bounded_compile_accepts_iff

#print axioms P11.Complexity.WorkTape.TwoTrack.Counter.increment_value
#print axioms P11.Complexity.WorkTape.TwoTrack.Counter.decrement_value
#print axioms P11.Complexity.WorkTape.TwoTrack.Counter.increment_wrap_iff
#print axioms P11.Complexity.WorkTape.TwoTrack.Counter.decrement_wrap_iff
#print axioms P11.Complexity.WorkTape.TwoTrack.Counter.compiled_counter
#print axioms P11.Complexity.WorkTape.TwoTrack.Counter.compiled_sweep
#print axioms P11.Complexity.WorkTape.TwoTrack.Counter.zero_flag
#print axioms P11.Complexity.WorkTape.TwoTrack.Counter.reset_value

#print axioms P11.Complexity.WorkTape.TwoTrack.first_exit_of_completed
#print axioms P11.Complexity.WorkTape.TwoTrack.linked_binary_replay
#print axioms P11.Complexity.WorkTape.TwoTrack.link_accepts_cases
#print axioms P11.Complexity.WorkTape.TwoTrack.FirstExit.unique_end
#print axioms P11.Complexity.WorkTape.TwoTrack.Counter.counter_first_exit
#print axioms P11.Complexity.WorkTape.TwoTrack.Counter.linked_counter
#print axioms P11.Complexity.WorkTape.TwoTrack.Counter.linked_counter_accepts_iff

#print axioms P11.Complexity.WorkTape.TwoTrack.Counter.compiled_seek
#print axioms P11.Complexity.WorkTape.TwoTrack.Counter.compiled_seek_out_of_range
#print axioms P11.Complexity.WorkTape.TwoTrack.Counter.rewind_first_exit
#print axioms P11.Complexity.WorkTape.TwoTrack.Counter.compiled_absolute_seek

#print axioms P11.Complexity.WorkTape.TwoTrack.Register.copy_right
#print axioms P11.Complexity.WorkTape.TwoTrack.Register.compare_flag
#print axioms P11.Complexity.WorkTape.TwoTrack.Register.add_value
#print axioms P11.Complexity.WorkTape.TwoTrack.Register.subtract_value
#print axioms P11.Complexity.WorkTape.TwoTrack.Register.subtract_borrow_iff
#print axioms P11.Complexity.WorkTape.TwoTrack.Register.compiled_register

#print axioms P11.Complexity.WorkTape.TwoTrack.Length.canonical_exact_width
#print axioms P11.Complexity.WorkTape.TwoTrack.Length.grow_replay
#print axioms P11.Complexity.WorkTape.TwoTrack.Length.compiled_input_length
#print axioms P11.Complexity.WorkTape.TwoTrack.Length.compiled_length_logarithmic

#print axioms P11.Complexity.WorkTape.TwoTrack.link_bounded_accepts_cases
#print axioms P11.Complexity.WorkTape.TwoTrack.Length.source_input_length
#print axioms P11.Complexity.WorkTape.TwoTrack.Length.with_length_accepts_iff

#print axioms P11.Complexity.WorkTape.TwoTrack.RowStride.spread_put
#print axioms P11.Complexity.WorkTape.TwoTrack.RowStride.four_steps
#print axioms P11.Complexity.WorkTape.TwoTrack.RowStride.bounded_expand
#print axioms P11.Complexity.WorkTape.TwoTrack.RowStride.compiled_bank

#print axioms P11.Complexity.WorkTape.TwoTrack.RowStride.bounded_expandN
#print axioms P11.Complexity.WorkTape.TwoTrack.RowStride.observe
#print axioms P11.Complexity.WorkTape.TwoTrack.RowStride.maxIndex_cells
#print axioms P11.Complexity.WorkTape.TwoTrack.RowStride.compiled_bank_power

#print axioms P11.Complexity.WorkTape.TwoTrack.Length.promote_first_exit
#print axioms P11.Complexity.WorkTape.TwoTrack.RowStride.FirstExit_widen
#print axioms P11.Complexity.WorkTape.TwoTrack.RowStride.first_exit_widenN
#print axioms P11.Complexity.WorkTape.TwoTrack.RowStride.with_bank_accepts_iff

#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.eval_flag
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.other_column
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.copy_destination
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.compare_flag
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.add_value
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.subtract_value
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.row_replay
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.compiled_bank_op

#print axioms P11.Complexity.WorkTape.TwoTrack.bounded_first_exit_of_completed
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.bank_first_exit
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.bank_borrow_iff
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.compiled_bank_seek
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.compiled_absolute_bank_seek

#print axioms P11.Complexity.WorkTape.TwoTrack.FirstExit.chain_bounded
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.compiled_lookup
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.matrixAddress_value
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.read_matrix_bit
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.compiled_matrix_lookup

#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.drive_command
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.LiveRun.compiled
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.multiplyAdd_live
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.compiled_multiply_add
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.compiled_matrix_address

#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.drive_command_before
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.Until.replay
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.multiplyAdd_until
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.compiled_computed_query

#print axioms P11.Complexity.WorkTape.TwoTrack.bounded_compile_from_iff
#print axioms P11.Complexity.WorkTape.TwoTrack.FirstExit.before_not_accepted
#print axioms P11.Complexity.WorkTape.TwoTrack.compiled_deterministic_call_iff
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.computed_query_first_exit
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.compiled_query_call_iff

#print axioms P11.Complexity.WorkTape.TwoTrack.FirstExit.sequential
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.unary_parameter_first_exit
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.compiled_unary_parameter
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.header_first_exit
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.compiled_header

#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.position_first_exit
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.spread_rows
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.boot_header_first_exit
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.compiled_blank_header

#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.relative_query_replay
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.graph_fields
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.graph_read_data
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.compiled_blank_graph_query

#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.origin_first_exit
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.compiled_graph_origin
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.graph_relative_observation
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.compiled_graph_lookup

#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.graphDelta_reach_iff
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.encoded_graph_counting_iff
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.graph_lookup_first_exit
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.compiled_graph_edge_call_iff

#print axioms P11.Complexity.WorkTape.TwoTrack.Guess.first_exit_for_stream
#print axioms P11.Complexity.WorkTape.TwoTrack.Guess.compiled_for_stream
#print axioms P11.Complexity.WorkTape.TwoTrack.Guess.exact_first_exit
#print axioms P11.Complexity.WorkTape.TwoTrack.Guess.realizes_value
#print axioms P11.Complexity.WorkTape.TwoTrack.Guess.never_accepts

#print axioms P11.Complexity.WorkTape.TwoTrack.Guess.compiled_guess_call_iff
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.vertex_range_first_exit
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.vertex_borrow_iff
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.vertexRows_other
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.compiled_vertex_range_call_iff

#print axioms P11.Complexity.WorkTape.TwoTrack.Guess.compiled_vertex_guess_iff
#print axioms P11.Complexity.WorkTape.TwoTrack.Guess.canonical_guess
#print axioms P11.Complexity.WorkTape.TwoTrack.Guess.compiled_vertex_index_iff

#print axioms P11.Complexity.WorkTape.TwoTrack.CommandLoop.compiled_driver_iff
#print axioms P11.Complexity.WorkTape.TwoTrack.CommandLoop.pad_bounded_iff
#print axioms P11.Complexity.WorkTape.TwoTrack.CommandLoop.pad_first
#print axioms P11.Complexity.WorkTape.TwoTrack.CommandLoop.pad_first_inverse

#print axioms P11.Complexity.WorkTape.TwoTrack.CommandLoop.Refines.compiled_iff
#print axioms P11.Complexity.WorkTape.TwoTrack.CommandLoop.Refines.compiled_charged
#print axioms P11.Complexity.WorkTape.TwoTrack.FirstExit.sequential_inverse

#print axioms P11.Complexity.WorkTape.TwoTrack.Guess.select_first_exit_for_stream
#print axioms P11.Complexity.WorkTape.TwoTrack.Guess.select_exact_return
#print axioms P11.Complexity.WorkTape.TwoTrack.Guess.accepted_return_is_vertex
#print axioms P11.Complexity.WorkTape.TwoTrack.Guess.select_any_vertex
#print axioms P11.Complexity.WorkTape.TwoTrack.Guess.select_never_accepts

#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.graph_lookup_costed_first_exit
#print axioms P11.Complexity.WorkTape.TwoTrack.CommandLoop.padded_block_returns
#print axioms P11.Complexity.WorkTape.TwoTrack.CommandLoop.graphBlock_replay
#print axioms P11.Complexity.WorkTape.TwoTrack.CommandLoop.graphBlock_return_is_exact
#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.accepts_an_outgoing_edge

#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.outgoing_edge_iff

#print axioms P11.Complexity.WorkTape.TwoTrack.AcceptReturn.from_acceptance
#print axioms P11.Complexity.WorkTape.TwoTrack.AcceptReturn.to_acceptance
#print axioms P11.Complexity.WorkTape.TwoTrack.AcceptReturn.at_accepting_boundary
#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.reaches_arc_boundary
#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.outgoing_return_iff
#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.returns_chosen_neighbour

#print axioms P11.Complexity.WorkTape.TwoTrack.CommandLoop.pending_of_boundary
#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.every_arc_return_is_neighbour

#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.commit_replay
#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.advance_from_arc
#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.advance_exact
#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.indexed_advance_iff

#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.decrement_zero_iff
#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.decrement_value
#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.decrement_frame
#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.compare_target_iff
#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.exact_walk_iff

#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.arith_padded_first
#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.arith_site_iff
#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.adv_site_iff

#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.decrement_site_exact
#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.countdown_exact_walk
#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.compiled_walk_iff

#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.reaches_arc_boundary_costed
#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.advance_from_arc_costed
#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.countdown_costed
#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.compiled_walk_time

#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.walk_boot_first_exit
#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.blank_walk_iff
#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.blank_walk_costed_iff
#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.blank_binary_space_exact

#print axioms P11.Complexity.WorkTape.TwoTrack.PreservedStride.two_steps
#print axioms P11.Complexity.WorkTape.TwoTrack.PreservedStride.first_inverse
#print axioms P11.Complexity.WorkTape.TwoTrack.PreservedStride.compiled_framed
#print axioms P11.Complexity.WorkTape.TwoTrack.PreservedStride.woven_rows
#print axioms P11.Complexity.WorkTape.TwoTrack.PreservedStride.split_bank

#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.virtual_walk_exact
#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.framed_return_sound
#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.framed_return_complete
#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.framed_result_aux

#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.pending_walk_bank
#print axioms P11.Complexity.WorkTape.TwoTrack.Outgoing.framed_banks_at_return

#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.setup_replay
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.setup_prepares_walk
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.index_decrement
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.total_increment

#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.claim_walk_iff
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.claim_bank_at_return
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.include_return_sound
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.include_return_complete

#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.scan_count_exact
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.compiled_survey_count_iff
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.count_only_iff_le_layer

#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.survey_edge_replay
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.survey_edge_first_return

#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.census_arithmetic_replay
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.census_arithmetic_first_return
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.census_equality_replay
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.census_equality_first_return
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.census_set_found_replay
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.census_set_found_first_return
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.query_replay
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.query_first_return

#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.observed_include_sound
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.observed_include_complete
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.flag_control_first_return
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.remembered_include_sound
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.remembered_include_complete
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.checked_edge_flag_iff
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.checked_target_false_iff

#print axioms P11.Complexity.WorkTape.TwoTrack.return_only_no_accept
#print axioms P11.Complexity.WorkTape.TwoTrack.return_only_first_exit_iff
#print axioms P11.Complexity.WorkTape.TwoTrack.CommandLoop.blocks_accept_via_return

#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.exact_suffix
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.compiled_iff
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.prepared_edge_iff
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.prepared_target_absent_iff

#print axioms P11.Complexity.WorkTape.TwoTrack.CommandLoop.boundary_extract
#print axioms P11.Complexity.WorkTape.TwoTrack.CommandLoop.returned_boundary_iff
#print axioms P11.Complexity.WorkTape.TwoTrack.CommandLoop.BoundaryRun.invariant
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.returning_boundary_iff
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.prepared_return_edge_iff
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.prepared_return_target_absent_iff

#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.arithmetic_bank_at_return
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.inclusion_bank_at_return
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.count_comparison_preserves
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.protected_at_return

#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.round_prepare_replay
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.round_prepare_first_return

#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.round_check_sound
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.round_check_complete
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.query_decrement
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.round_increment
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.depth_increment

#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.Round.round_return_sound
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.Round.round_return_complete
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.Round.round_next_total

#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.layer_step_sound
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.layer_step_complete
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.guard_replay
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.guard_first_return

#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.LayerLoop.loop_sound
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.LayerLoop.loop_complete

#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.final_target_first_return
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.prepared_complement_iff
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.compiled_prepared_complement_iff

#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.blank_seed_first_return
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.bank_pad_first_return
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.blank_complement_iff
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.blank_complement_space_exact
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.configuration_complement_on_literal_matrix
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.configuration_complement_space

#print axioms P11.Complexity.WorkTape.PowerWord.decode_encode
#print axioms P11.Complexity.WorkTape.PowerWord.invalid_isolated
#print axioms P11.Complexity.WorkTape.PowerWord.padded_accepts
#print axioms P11.Complexity.WorkTape.PowerWord.matrix_slices
#print axioms P11.Complexity.WorkTape.PowerWord.virtual_read_eq

#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.shift_physical_first_return
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.select_bit_first_return

#print axioms P11.FixedTyping.MinimumAnchorSplice.simultaneous_returns
#print axioms P11.FixedTyping.MinimumAnchorSplice.simultaneous_anchor_returns
#print axioms P11.FixedTyping.LocalPeriod.geometric_ratio
#print axioms P11.FixedTyping.LocalPeriod.period_arithmetic
#print axioms P11.FixedTyping.LocalPeriod.local_degree_arithmetic
#print axioms P11.FixedTyping.LocalPeriod.minimal_degree_arithmetic

#print axioms P11.FixedTyping.BinaryCFG.Parse.markedCount_eq_countP
#print axioms P11.FixedTyping.BinaryCFG.Parse.balanced_marked_subtree
#print axioms P11.FixedTyping.LocalPeriod.power_test_of_positive_context
#print axioms P11.FixedTyping.LocalPeriod.add_code
#print axioms P11.FixedTyping.LocalPeriod.codes_have_total

#print axioms P11.FixedTyping.BinaryCFG.CutFrontier.replay_old
#print axioms P11.FixedTyping.BinaryCFG.CutFrontier.replay_yield
#print axioms P11.FixedTyping.BinaryCFG.CutFrontier.bounds
#print axioms P11.FixedTyping.BinaryCFG.CutFrontier.count
#print axioms P11.FixedTyping.BinaryCFG.CutFrontier.filter_between
#print axioms P11.FixedTyping.BinaryCFG.CutFrontier.locations_tile
#print axioms P11.FixedTyping.BinaryCFG.CutFrontier.between_cuts
#print axioms P11.FixedTyping.BinaryCFG.CutFrontier.replay_between_cuts

#print axioms P11.FixedTyping.BinaryCFG.CutFrontier.location_focus
#print axioms P11.FixedTyping.BinaryCFG.CutFrontier.exists_large_subtree
#print axioms P11.FixedTyping.BinaryCFG.CutFrontier.min_band_subtree
#print axioms P11.FixedTyping.BinaryCFG.CutFrontier.exists_band_in_lot
#print axioms P11.FixedTyping.Interchange.Literal.PaddedSpan.leftTag_sound
#print axioms P11.FixedTyping.Interchange.Literal.PaddedSpan.rightTag_sound
#print axioms P11.FixedTyping.Interchange.Literal.PaddedSpan.splice_of_tags
#print axioms P11.FixedTyping.Interchange.Literal.GrammarCut.Data.exchange_of_tags
#print axioms P11.FixedTyping.Interchange.Literal.GrammarCut.leftTag_fits
#print axioms P11.FixedTyping.Interchange.Literal.GrammarCut.rightTag_fits
#print axioms P11.FixedTyping.Interchange.Literal.GrammarCut.unboundTag_boundTag
#print axioms P11.FixedTyping.Interchange.Literal.GrammarCut.compact_record_card

#print axioms P11.FixedTyping.LocalPeriod.term_peak
#print axioms P11.FixedTyping.LocalPeriod.binomial_peak_sum
#print axioms P11.FixedTyping.LocalPeriod.binomial_one_step
#print axioms P11.FixedTyping.LocalPeriod.binomial_from_records
#print axioms P11.FixedTyping.LocalPeriod.maximal_choice_arithmetic
#print axioms P11.FixedTyping.LocalPeriod.period_from_counts

#print axioms P11.FixedTyping.BinaryCFG.Mark.locate_exact
#print axioms P11.FixedTyping.BinaryCFG.Mark.merge_locations
#print axioms P11.FixedTyping.BinaryCFG.Mark.pack_ordered_locations
#print axioms P11.FixedTyping.BinaryCFG.Plan.replayMixed_yield
#print axioms P11.FixedTyping.BinaryCFG.BatchSite.same_alternative
#print axioms P11.FixedTyping.BinaryCFG.BatchSite.width_eq_of_typed_key
#print axioms P11.FixedTyping.LocalPeriod.powerWord_letter
#print axioms P11.FixedTyping.LocalPeriod.slice_same_phase
#print axioms P11.FixedTyping.LocalPeriod.equal_period_frames
#print axioms P11.FixedTyping.LocalPeriod.extend_in_aligned_lot
#print axioms P11.FixedTyping.LocalPeriod.selectedCells_spec
#print axioms P11.FixedTyping.LocalPeriod.repeated_idempotent_cells
#print axioms P11.FixedTyping.LocalPeriod.shorter_idempotent_in_minimal

#print axioms P11.FixedTyping.BinaryCFG.CutFrontier.Tiles.partition
#print axioms P11.FixedTyping.BinaryCFG.CutFrontier.replay_parts
#print axioms P11.FixedTyping.BinaryCFG.CutFrontier.filter_exact_middle
#print axioms P11.FixedTyping.BinaryCFG.CutFrontier.bound_selected_piece
#print axioms P11.FixedTyping.LocalPeriod.FramedSite.replacement_eq
#print axioms P11.FixedTyping.LocalPeriod.FramedSite.replay_spelling
#print axioms P11.FixedTyping.LocalPeriod.exists_framed_in_lot
#print axioms P11.FixedTyping.LocalPeriod.Packet.dense_shared_frames
#print axioms P11.FixedTyping.LocalPeriod.aligned_lot_packets
#print axioms P11.FixedTyping.LocalPeriod.aligned_lot_group
#print axioms P11.FixedTyping.LocalPeriod.padded_commutation
#print axioms P11.FixedTyping.LocalPeriod.padded_collapse
#print axioms P11.FixedTyping.LocalPeriod.code_of_neutral_return

#print axioms P11.FixedTyping.BinaryCFG.CutFrontier.replay_reference_parts
#print axioms P11.FixedTyping.LocalPeriod.replay_cell_middles
#print axioms P11.FixedTyping.LocalPeriod.vectorCells_savings
#print axioms P11.FixedTyping.LocalPeriod.vectorCells_type
#print axioms P11.FixedTyping.LocalPeriod.exists_short_minimal_cells
#print axioms P11.FixedTyping.LocalPeriod.exists_power_cell_alternative

#print axioms P11.FixedTyping.LocalPeriod.aligned_slice
#print axioms P11.FixedTyping.LocalPeriod.FramedSite.interior_factor
#print axioms P11.FixedTyping.LocalPeriod.exists_minimal_framed_alternative
#print axioms P11.FixedTyping.LocalPeriod.common_minimal_sites_in_lots
#print axioms P11.FixedTyping.LocalPeriod.signedSums_card
#print axioms P11.FixedTyping.LocalPeriod.selected_difference_mem
#print axioms P11.FixedTyping.LocalPeriod.distinct_cons
#print axioms P11.FixedTyping.LocalPeriod.greedy_sites
#print axioms P11.FixedTyping.LocalPeriod.choose_distance_codes

#print axioms P11.FixedTyping.BinaryCFG.Mark.terminal_at_position
#print axioms P11.FixedTyping.BinaryCFG.Mark.exists_unchanged_leaf
#print axioms P11.FixedTyping.BinaryCFG.Mark.protect_positions
#print axioms P11.FixedTyping.Interchange.Literal.GrammarCut.exists_three_way_cut
#print axioms P11.FixedTyping.LocalPeriod.equal_totals_of_exchange
#print axioms P11.FixedTyping.LocalPeriod.exchange_mask_eq
#print axioms P11.FixedTyping.Interchange.Literal.GrammarCut.compact_counting_reduction

#print axioms P11.FixedTyping.LocalPeriod.FramedSite.fringe_position
#print axioms P11.FixedTyping.LocalPeriod.FramedSite.protect
#print axioms P11.FixedTyping.LocalPeriod.FramedSite.protect_group
#print axioms P11.FixedTyping.LocalPeriod.FramedSite.protect_group_boundaries
#print axioms P11.FixedTyping.LocalPeriod.layout_gap_slice

#print axioms P11.FixedTyping.BinaryCFG.Mark.locations_adjacent
#print axioms P11.FixedTyping.LocalPeriod.FramedSite.consecutive_site_markers
#print axioms P11.FixedTyping.BinaryCFG.Layout.gap_between_neighbors
#print axioms P11.FixedTyping.LocalPeriod.FramedSite.actual_gap_between_sites

#print axioms P11.FixedTyping.LocalPeriod.FramedSite.aligned_gap_word
#print axioms P11.FixedTyping.LocalPeriod.FramedSite.actual_pure_gap_between_sites
#print axioms P11.FixedTyping.LocalPeriod.FramedSite.equal_aligned_widths
#print axioms P11.FixedTyping.LocalPeriod.FramedSite.single_installations_share_context

#print axioms P11.FixedTyping.BinaryCFG.Mark.replayAt_full
#print axioms P11.FixedTyping.BinaryCFG.CutFrontier.locations_witnessed
#print axioms P11.FixedTyping.BinaryCFG.CutFrontier.replay_witnessed_tiles
#print axioms P11.FixedTyping.BinaryCFG.CutFrontier.Region.exists_short
#print axioms P11.FixedTyping.BinaryCFG.CutFrontier.Recipe.accepted

#print axioms P11.FixedTyping.LocalPeriod.FramedSite.replacement_recipe
#print axioms P11.FixedTyping.LocalPeriod.FramedSite.both_installations_share_context
#print axioms P11.FixedTyping.LocalPeriod.FramedSite.padded_collapse_at_sites
#print axioms P11.FixedTyping.LocalPeriod.SitePath.exists_from_list
#print axioms P11.FixedTyping.LocalPeriod.SitePath.exists_returning_slice
#print axioms P11.FixedTyping.LocalPeriod.SitePath.short_return_factor
#print axioms P11.FixedTyping.LocalPeriod.SitePath.exists_short_code

#print axioms P11.FixedTyping.BinaryCFG.AcceptingEnvelope.exists_short
#print axioms P11.FixedTyping.LocalPeriod.FramedSite.least_sites
#print axioms P11.FixedTyping.LocalPeriod.FramedSite.selected_sites
#print axioms P11.FixedTyping.LocalPeriod.FramedSite.choose_native_codes
#print axioms P11.FixedTyping.LocalPeriod.permutations_have_short_exterior

#print axioms P11.FixedTyping.LocalPeriod.accepted_code_family
#print axioms P11.FixedTyping.Interchange.Literal.GrammarCut.compact_inside_perm
#print axioms P11.FixedTyping.Interchange.Literal.GrammarCut.actual_compact_count
#print axioms P11.FixedTyping.LocalPeriod.count_from_code_list
#print axioms P11.FixedTyping.LocalPeriod.count_from_site_family
#print axioms P11.FixedTyping.LocalPeriod.no_small_period_bound_from_count_family

#print axioms P11.FixedTyping.BinaryCFG.Parse.exists_typed_shortest_bounded_height
#print axioms P11.FixedTyping.LocalPeriod.lot_budget
#print axioms P11.FixedTyping.LocalPeriod.ample_window
#print axioms P11.FixedTyping.LocalPeriod.FramedSite.extendWindow_replacement
#print axioms P11.FixedTyping.LocalPeriod.local_period_bound_from_lots
#print axioms P11.FixedTyping.LocalPeriod.representative_of_window_bound
#print axioms P11.FixedTyping.LocalPeriod.local_power_representative

#print axioms P11.FixedTyping.LocalPeriod.exists_jump_partition
#print axioms P11.FixedTyping.LocalPeriod.Jump.pure_of_stable
#print axioms P11.FixedTyping.LocalPeriod.jump_piece_cover
#print axioms P11.FixedTyping.LocalPeriod.replace_fixed_pieces
#print axioms P11.FixedTyping.LocalPeriod.corner_power_of_uniform
#print axioms P11.FixedTyping.LocalPeriod.transient_representative_by_local_period

#print axioms P11.FixedTyping.LocalPeriod.transientCost_degree
#print axioms P11.FixedTyping.LocalPeriod.all_representatives_degree_28
#print axioms P11.FixedTyping.GeneralCFG.representative_degree_28_from_general
#print axioms P11.FixedTyping.GeneralCFG.uniform_word_evidence_degree_30
#print axioms P11.FixedTyping.GeneralCFG.executable_word_evidence_degree_30
#print axioms P11.FixedTyping.GeneralCFG.evidence_degree_30_for_letter_types

#print axioms P11.Complexity.WorkTape.packed_write_arithmetic
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.bitPatch_value
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.compiled_bitPatch

#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.Until.graft
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.bit_mask_replay
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.bit_mask_first_return
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.verified_patch_until
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.verified_patch_replay
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.verified_patch_first_return
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.addressed_patch_until
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.addressed_patch_replay
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.addressed_patch_first_return

#print axioms P11.Complexity.WorkTape.TwoTrack.FirstExit.chain_first
#print axioms P11.Complexity.WorkTape.TwoTrack.Wide.lookup_observation_first_exit
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.packed_read_first_return
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.ordinal_decoder_first_return
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.original_observations_replay
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.original_observations_first_return
#print axioms P11.Complexity.WorkTape.TwoTrack.FirstExit.tag
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.decoded_observations_replay

#print axioms P11.Complexity.WorkTape.TwoTrack.FirstExit.thenDispatch
#print axioms P11.Complexity.WorkTape.TwoTrack.FirstExit.dispatch_inv
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.instructionTag_injective
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.source_action_replay
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.source_action_first_return
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.address_arithmetic
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.address_move_replay
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.address_move_first_return
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.tableUnpack_pack
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.tabulated_action
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.source_table_replay

#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.const_address_replay
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.const_address_first_return
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.copy_address_replay
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.stable_patch_replay
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.stable_patch_first_return
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.both_moves_replay
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.live_instruction_replay
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.live_instruction_first_return
#print axioms P11.Complexity.WorkTape.TwoTrack.SurveyTape.Flagged.live_readback_step
#print axioms P11.Complexity.WorkTape.PowerWord.carry_prefix_slice
