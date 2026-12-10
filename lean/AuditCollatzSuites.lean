import CollatzSuites

/-! # Transitive Axiom Audit for Papers 09–12 & 16 -/

-- Paper 09: Dirichlet–Cartier operators, basin distance, periodic & finite-level obstructions
#print axioms Langlands.CartierFluxCost.collatz_reachesOne_of_cartier_flux_lt_two
#print axioms Langlands.DirichletCartierRange.poly_mem_range_iff
#print axioms Langlands.DirichletCartierRange.collatz_reachesOne_iff_mem_range_dirichlet
#print axioms Langlands.DirichletCartierRange.range_sub_cartierOp_dense
#print axioms Langlands.DirichletCartierSharp.iterLog_poly_mem_range_iff
#print axioms Langlands.CartierBasinDistance.cartier_dist_sq_eq_inv_tsum
#print axioms Langlands.CartierBasinDistance.cartier_iInf_norm_sq_eq_inv_tsum
#print axioms Langlands.CartierBasinDistance.collatz_of_cartier_trial_vectors
#print axioms Langlands.CartierObstructions.finite_depth_fixed_point_eq_zero
#print axioms Langlands.ComponentDensity85.level_certificate_iff_uniform_expansion
#print axioms Langlands.ComponentDensity85.subeigenfunction_eigenvalue_le_mean
#print axioms Langlands.CartierObstructions.periodic_profile_variational_defect_nonuniform
#print axioms Langlands.CartierObstructions.nonuniformVariationalDefect_ge
#print axioms Langlands.WorstLiftRigidity.no_nonzero_nonneg_subeigenfunction_at_one
#print axioms Langlands.WorstLiftRigidity.strict_endpoint_gap_at_one

-- Paper 10: Polynomial & prime-polynomial first-passage descent + synchronization
#print axioms Langlands.PassageDescentBook.collatz_twoCondition_polylog_descent
#print axioms Langlands.PassageDescentBook.collatz_twoCondition_power_descent
#print axioms Langlands.PassageDescentBook.collatz_polynomial_polylog_descent
#print axioms Langlands.PassageDescentBook.collatz_polynomial_power_descent
#print axioms Langlands.PassageDescentBook.collatz_prime_polynomial_polylog_descent
#print axioms Langlands.TwoSquareSynchronization.collatz_quadratic_shift_synchronization

-- Paper 11: 3-adic Syracuse measure exceptional cylinders, multifractal spectrum & moments
#print axioms Langlands.SyracuseMeasureBook.cylMass_max_asymp
#print axioms Langlands.SyracuseMeasureBook.thick_limsup_pos_iff_orbit
#print axioms Langlands.SyracuseMeasureBook.thick_endpoint_dimH_zero
#print axioms Langlands.SyracuseMeasureBook.fair_multifractal_spectrum
#print axioms Langlands.SyracuseMeasureBook.cylDensity_child_ge_two_sevenths
#print axioms Langlands.SyracuseMeasureBook.slowPeriodic_not_record

-- Paper 12: Open-path FIRST descent & infinite two-sided cycle sieve
#print axioms Langlands.TwoTorusCircuit.steiner_one_circuit_syracuse
#print axioms Langlands.SimonsTwoCircuit.simons_two_circuit_syracuse
#print axioms Langlands.OpenCircuitDescent.open_circuit_strict_descent
#print axioms Langlands.FareyOpenDescent.open_circuit_strict_descent_le_five
#print axioms Langlands.ConditionalRunEnvelope.first_descent_le_81_above_floor
#print axioms Langlands.ConditionalRunEnvelope.first_descent_le_91_above_floor
#print axioms Langlands.ConditionalRunEnvelope.conditional_no_le_91_circuit_cycle_collatz
#print axioms Langlands.ConditionalRunEnvelope.envelope_sharpness_82_control
#print axioms Langlands.ConditionalRunEnvelope.envelope_sharpness_92_control
#print axioms Langlands.TwoSidedCycleSieve.excluded_schedule_no_pos_cycle
#print axioms Langlands.TwoSidedCycleSieve.excluded_schedule_exists_pos_rat_cycle
#print axioms Langlands.UniversalCycleBounds.cycle_first_two_prefixes_expand
#print axioms Langlands.UniversalCycleBounds.prefix_drop_rhin_height_bound
#print axioms Langlands.UniversalCycleBounds.cycle_min_jensen_bound
#print axioms Langlands.UniversalCycleBounds.jensen_strictly_improves_linear
#print axioms Langlands.UniversalCycleBounds.linFormHyp_rhin10_820_all_positive
#print axioms Langlands.UniversalCycleBounds.prefix_drop_rhin_height_bound_820
#print axioms Langlands.FareyOpenDescent12.open_circuit_first_descent_le_twelve
#print axioms Langlands.FareyOpenDescent12.no_le_twelve_circuit_cycle_collatz
#print axioms Langlands.MatveevBridge.matveevThreeLogHyp_proved
#print axioms Langlands.MatveevBridge.syracuse_clock_excess_subLog3_unconditional
#print axioms Langlands.MatveevBridge.open_circuit_effective_K_bound_subLog3_unconditional
#print axioms Langlands.MatveevBridge.positive_window_emptiness_subLog3_unconditional
#print axioms Langlands.ParadoxicalSegments.paradoxical_effective_finiteness
#print axioms Langlands.ParadoxicalSegments.paradoxical_le_four_runs_classification
#print axioms Langlands.ParadoxicalSegments.paradoxical_gt_25_ge_five_runs

-- Paper 16: Frobenius history fields of Collatz orbits
#print axioms Langlands.History.actual_A_mem_iff_reachesOne
#print axioms Langlands.History.A_mem_iff_ordinary_hits_one
#print axioms Langlands.History.relation_iff_bounded_first_collision
#print axioms Langlands.History.relation_iff_sharp_first_collision
#print axioms Langlands.History.first_hit_eq_log2_least_relation_height
#print axioms Langlands.History.hit_by_iff_quartic_relation
#print axioms Langlands.History.minpoly_unit_history
#print axioms Langlands.History.actual_unit_intersection_iff_reachesOne
#print axioms Langlands.History.historyField_inf_ne_bot_iff_meet
#print axioms Langlands.History.disjoint_history_inf_eq_bot
#print axioms Langlands.JointPresentation.actualKernel_eq_edgeIdeal
#print axioms Langlands.JointPresentation.actual_identity_iff_mem_edgeIdeal
#print axioms Langlands.JointPresentation.edgeIdeal_isPrime
#print axioms Langlands.JointAutomorphisms.end_eq_flip
#print axioms Langlands.JointAutomorphisms.all_reach_one_iff_only_identity_global
#print axioms Langlands.JointAutomorphisms.all_reach_one_iff_card_aut_eq_two

-- Paper 10: Sharp 2-adic pullback & unconditional quantitative polynomial synchronization (+ P07 ShortcutPair)
#print axioms Collatz.ShortcutPair.square_root_tail
#print axioms Collatz.ShortcutPair.finite_count_bound
#print axioms Langlands.PadicPullback.haar_preimage_le_of_scaled_isometry
#print axioms Langlands.PadicPullback.padic_pullback_bound
#print axioms Langlands.PadicPullback.padic_pullback_sharp
#print axioms Langlands.PadicPullback.polynomial_synchronization_unconditional
#print axioms Langlands.PadicPullback.quadratic_synchronization_X_sq
#print axioms Langlands.PadicPullback.quadratic_synchronization_X_sq_add_one

-- Paper 15: Cubic Brauer weight-one Collatz & generic two-block criterion
#print axioms Langlands.JointBrauerOccurrence.joint_occurrence
#print axioms Langlands.BrauerExample21787.terminating_control_same_site_and_delayed
#print axioms Langlands.HeckeSeamPacket.ramifiedMass_eq
#print axioms Langlands.HeckeSeamPacket.finite_panel_projector
#print axioms Langlands.BrauerGenericTwoBlock.generic_two_block_criterion

-- Paper 11 completion: (0, 8/15] endpoint loci, general-r child floor, p(2/3)=0, r=2/3 transfer operator
#print axioms Langlands.SyracuseMeasureBook.normCylMass_mono
#print axioms Langlands.SyracuseMeasureBook.cylMass_max_asymp_le_eight_fifteenths
#print axioms Langlands.SyracuseMeasureBook.thick_limsup_pos_iff_orbit_all
#print axioms Langlands.SyracuseMeasureBook.minEndpoint_eq_fair_all
#print axioms Langlands.SyracuseMeasureBook.thick_endpoint_dimH_zero_all
#print axioms Langlands.SyracuseMeasureBook.cylDensity_child_ge_general
#print axioms Langlands.SyracuseMeasureBook.cylDensity_child_floor_attained_general
#print axioms Langlands.SyracuseMeasureBook.peakNorm_submul
#print axioms Langlands.SyracuseMeasureBook.peakGrowthRate_continuousOn
#print axioms Langlands.SyracuseMeasureBook.subcritical_peak_scaling_iff_p_two_thirds_zero
#print axioms Langlands.SyracuseMeasureBook.log_5163_div_5000_lt
#print axioms Langlands.SyracuseMeasureBook.no_continuous_fixed_point_at_two_thirds
#print axioms Langlands.SyracuseMeasureBook.projected_chain_nilpotent_on_mean_zero
#print axioms Langlands.SyracuseMeasureBook.projected_operator_K_power_kills_mean_zero

-- Paper 05: Cubic Rank Gains & Collatz Record Pivots
#print axioms Langlands.RecordPivotTheorem.theoremA_arithmetic
#print axioms Langlands.RecordPivotNoTriple.no_three_consecutive_dyadic_exits
#print axioms Langlands.RecordPivotPlane.paired_marked_rank_gain
#print axioms Langlands.Paper05SelmerAndRootNumbers.curve_W_iso_E
#print axioms Langlands.Paper05SelmerAndRootNumbers.global_root_number_sign
#print axioms Langlands.Paper05SelmerAndRootNumbers.exponential_three_selmer_corank_gain

-- Paper 09 completion & computability
#print axioms Langlands.Paper09Completion.cartier_dist_sq_second_order
#print axioms Langlands.Paper09Computability.computable_distance_equivalences

-- Paper 12 completion & Paper 15 cubic carrier gap
#print axioms Langlands.Paper12Completion.excluded_schedule_no_pos_cycle_all
#print axioms Langlands.Paper12Completion.paradoxical_effective_finiteness_exact
#print axioms Langlands.CubicCarrierGap.dyadic_gap_of_quadratic_gap

-- Paper 19: Terminal Residue Cantor Support
#print axioms Collatz.TerminalResidueCantor.finite_path_diameter_budget
#print axioms Collatz.TerminalResidueCantor.safe_sibling_cycle_budget_from_density

-- Paper 20: Flat Collatz Cycles & Amplitude
#print axioms Collatz.FlatCycles.OddCycle.spacing_seven_small
#print axioms Collatz.FlatCycles.OddCycle.spacing_seven_of_middle_cover

-- Paper 21: Pointwise Clock Laws & Computability
#print axioms Collatz.PointwiseClockLaws.folding_atom_bound
#print axioms Collatz.PointwiseClockLaws.relation_height_histogram_eq_shortcut
#print axioms Collatz.PointwiseClockLaws.growth_rate_iterated_forward

-- Paper 23: Whole Descent Benford Ergodicity
#print axioms Collatz.WholeDescentBenford.valuation_ergodicity_of_window_estimates
#print axioms Collatz.WholeDescentBenford.valuation_bottom_bound

-- Paper 24: Collatz Fibre Equidistribution & Primes
#print axioms Collatz.FibreEquidistribution.visits_iff_landing_of_height
#print axioms Collatz.FibreEquidistribution.all_odd_growth

-- Paper 25: Prescribed Collatz Continuations & Horizon
#print axioms Collatz.PrescribedContinuations.appendix_source_nonzero
#print axioms Collatz.PrescribedContinuations.zero_block_source_bound

-- P05: Exact Synchronization Rates
#print axioms Collatz.SynchronizationRates.beta_eq_sqrt_six
#print axioms Collatz.SynchronizationRates.periodic_set_discrepancy
#print axioms Collatz.SynchronizationRates.exact_absorption_cylinder_discrepancy
#print axioms Collatz.SynchronizationRates.sparse_visits_to_one
#print axioms Collatz.SynchronizationRates.exact_gao_adapter
#print axioms Collatz.SynchronizationRates.gao_adapter_rate_transfer
#print axioms Collatz.SynchronizationRates.tripling_eq_iff_absorbed
#print axioms Collatz.SynchronizationRates.tripling_dyadic_shell_exact_count
#print axioms Collatz.SynchronizationRates.finite_block_adjacent_defect_count
#print axioms Collatz.SynchronizationRates.finite_block_average_disagreement
#print axioms Collatz.SynchronizationRates.early_merger_witness_transfer
#print axioms Collatz.SynchronizationRates.synchronized_korec_scale_ineq
#print axioms Collatz.SynchronizationRates.synchronized_tao_scale_ineq
#print axioms Collatz.SynchronizationRates.harmonic_sum_le_of_counting_bound

-- P09: Gao Density One Quantitative
#print axioms Collatz.GaoCoalescence.dyadicProportion_tendsto_one
#print axioms Collatz.GaoDensityOneQuantitative.deficiency_bound

-- P11: Collatz Extremal Coefficients
#print axioms Collatz.ExtremalCoefficients.rhoClass_eq_sum
#print axioms Collatz.ExtremalCoefficients.drift_certificate_telescope
#print axioms Collatz.ExtremalCoefficients.first_moment_summable_of_ceilingFn_neg

-- P12: Tilted Syracuse Laws
#print axioms Collatz.TiltedSyracuseLaws.Transfer.transfer_increment
#print axioms Collatz.TiltedSyracuseLaws.Transfer.variation_increment_antitone

-- P13: Gao Count Rigidity
#print axioms Collatz.GaoCountRigidity.wordTax_exact
#print axioms Collatz.GaoCountRigidity.wordResidualBudget_lt

-- P14: Collatz Mean Maximum
#print axioms Collatz.MeanMaximum.ballotConstant_decimal_enclosure
#print axioms Collatz.MeanMaximum.theorem_two

-- P05 UNCONDITIONAL Main Theorem (via 139-module N04* + FlagshipActualOrdinaryHaarTail)
#print axioms Collatz.FlagshipActualHaarTail.actual_balanced_haar_survival_tail
#print axioms Collatz.FlagshipActualHaarTail.actual_ordinary_haar_survival_tail
#print axioms Collatz.FlagshipActualHaarTail.actualU_first_balanced_clock_ae
#print axioms Collatz.SynchronizationRates.unconditional_shortcut_survival_rate
#print axioms Collatz.SynchronizationRates.unconditional_duran_sequence_rate
#print axioms Collatz.SynchronizationRates.unconditional_absorption_discrepancy_rate
#print axioms Collatz.SynchronizationRates.ordinarySurvivalProp_eq_haar
#print axioms Collatz.SynchronizationRates.unconditional_ordinary_survival_rate
#print axioms Collatz.SynchronizationRates.unconditional_gao_sharp_rate

-- Paper 19 round-2 upgrades: Shell, Carrier, Compactification, Coding, Convolution, CapNumerics
#print axioms Collatz.TerminalResidueCantor.harmonic_shell_limit_of_prefix_mean
#print axioms Collatz.TerminalResidueCantor.critical_carrier_of_ae_ball_charges
#print axioms Collatz.TerminalResidueCantor.tree_compactification
#print axioms Collatz.TerminalResidueCantor.node_residue_injective
#print axioms Collatz.TerminalResidueCantor.convolution_modulation_ae_derivative
#print axioms Collatz.TerminalResidueCantor.located_interval_of_residue_bound

-- Paper 23 round-2 upgrades: unconditional weighted Erdos-Turan & shortcut/base-3 discrepancy rate
#print axioms Collatz.WholeDescentBenford.marked_weighted_erdos_turan
#print axioms Collatz.WholeDescentBenford.shortcut_discrepancy_sup_rate
#print axioms Collatz.WholeDescentBenford.shortcut_descent_discrepancy_rate

-- Paper 25 round-2 upgrades: BinaryGaps, DensityTwoThirds (0.32m), HankelRankOne, AlternatingSchedules
#print axioms Collatz.PrescribedContinuations.binary_endpoint_fibre_bound_eight_fifteenths
#print axioms Collatz.PrescribedContinuations.density_two_thirds_occurrence_count
#print axioms Collatz.PrescribedContinuations.hankel_exact_one
#print axioms Collatz.PrescribedContinuations.sustained_growth_finite_count

-- P12 round-2 upgrades: infinite 3-adic law, martingale/Pinsker consumer (lem:consumer b), L2 nonexistence
#print axioms Collatz.TiltedSyracuseLaws.PadicLaw.law_marginal
#print axioms Collatz.TiltedSyracuseLaws.HaarDensity.geometric_no_L2_density
#print axioms Collatz.TiltedSyracuseLaws.DensityMartingale.absolutelyContinuous_of_summable_information
#print axioms Collatz.TiltedSyracuseLaws.Consumer.summable_information_consumer

-- Paper 20 round-2 upgrades: lem:wobble, lem:phase, lem:grid, 32-jump/CF/grouped/octave amplitude covers, uniform block little-o
#print axioms Collatz.FlatCycles.OddCycle.amplitude_oscillation
#print axioms Collatz.FlatCycles.OddCycle.FloorProfile.maximum_height
#print axioms Collatz.FlatCycles.OddCycle.FloorProfile.arbitrary_height_size
#print axioms Collatz.FlatCycles.OddCycle.realized_phase_prefix_bound
#print axioms Collatz.FlatCycles.RotationCount.reduced_rational_grid
#print axioms Collatz.FlatCycles.Oscillation32.oscillation_certificate
#print axioms Collatz.FlatCycles.ContinuedFractionCover.finite_period_gap
#print axioms Collatz.FlatCycles.AmplitudeGroups.group_count_certificate
#print axioms Collatz.FlatCycles.OddCycle.amplitude_below_tail
#print axioms Collatz.FlatCycles.OddCycle.amplitude_of_effectiveSalikhov
#print axioms Collatz.FlatCycles.PeriodPacking.uniform_block_little_o
#print axioms Collatz.FlatCycles.PeriodPacking.weighted_uniform_block_little_o
#print axioms Collatz.FlatCycles.PeriodPacking.CycleFamily.critical_uniform_block_little_o
#print axioms Collatz.FlatCycles.PeriodPacking.CycleFamily.weighted_critical_uniform_block_little_o

-- TaoCollatz bridge (gotrevor/tao-collatz v4.36.0)
#print axioms Collatz.TaoBridge.colMin_eq_attainedMin
#print axioms Collatz.TaoBridge.tao_collatz
#print axioms Collatz.TaoBridge.tao_collatz_quantitative
#print axioms Collatz.TaoBridge.tao_collatz_quantitative_fully_explicit
#print axioms Collatz.TaoBridge.almostAll_shortcut_descent
#print axioms Collatz.TaoBridge.minimum_tail_bound
#print axioms Collatz.TaoBridge.logarithmic_minimum_tightness
#print axioms Collatz.TaoBridge.cutoff_logDensities_tendsto_one

-- Collatz Brownian Motion (Donsker + BrownianMotionExistence from atlas-lean v4.36.0)
#print axioms Collatz.BrownianMotion.exists_brownian_minimum_target
#print axioms Collatz.BrownianMotion.exists_geometric_limit_with_fate
#print axioms Collatz.BrownianMotion.geometric_syracuse_donsker
#print axioms Collatz.BrownianMotion.iid_invariance_principle
#print axioms Collatz.BrownianMotion.gaussianConv_semigroup
#print axioms Collatz.BrownianMotion.one_window_comparison
#print axioms Collatz.BrownianMotion.multi_gaussian_window_upper
#print axioms Collatz.BrownianMotion.md_landing_iteration
#print axioms Collatz.BrownianMotion.md_tail
#print axioms Collatz.BrownianMotion.minimum_law_tail_decay
#print axioms Collatz.BrownianMotion.time_to_minimum_half_density
#print axioms Collatz.BrownianMotion.invariant_set_theorem
#print axioms Collatz.BrownianMotion.invariant_gaussian_clock

-- Paper 09 upgrade: Exact Finite-Support Cartier Variational Duality & Predecessor-Subtree Flow
#print axioms Langlands.CartierFiniteFlowDuality.subtreeFlow_coord_eq_predecessor_sum
#print axioms Langlands.CartierFiniteFlowDuality.subtreeFlow_residual_eq
#print axioms Langlands.CartierFiniteFlowDuality.subtreeFlow_energy_eq
#print axioms Langlands.CartierFiniteFlowDuality.finite_cartier_energy_ge
#print axioms Langlands.CartierFiniteFlowDuality.finite_cartier_iInf_eq_inv_stayingMass
#print axioms Langlands.CartierFiniteFlowDuality.finite_cartier_normalized_tendsto_atTop
#print axioms Langlands.CartierFiniteFlowDuality.finite_support_trial_stayingMass_ge

-- Paper 11 upgrade: 5-Gap Mod-729 Extended Periodic-Root Exclusion (period mean <= 11/10)
#print axioms Langlands.SyracuseExtendedRootExclusion.mod729_five_gap_certificate
#print axioms Langlands.SyracuseExtendedRootExclusion.blocks5_weight_lower
#print axioms Langlands.SyracuseExtendedRootExclusion.slowPeriodic_implies_slowPeriodicAt_11_10
#print axioms Langlands.SyracuseExtendedRootExclusion.extended_slowPeriodic_count
#print axioms Langlands.SyracuseExtendedRootExclusion.extended_dense_rational_surplus_exclusion
#print axioms Langlands.SyracuseExtendedRootExclusion.extended_slowPeriodic_not_record

-- Mazur explicit positive lower density bridge (dleen/CollatzPositiveDensity v4.36.0)
#print axioms Collatz.MazurPositiveDensityBridge.collatz_eq_tao_col
#print axioms Collatz.MazurPositiveDensityBridge.explicit_positive_density_reaches_one
#print axioms Collatz.MazurPositiveDensityBridge.explicit_positive_density_joint_reaches_one
#print axioms Collatz.MazurPositiveDensityBridge.explicit_positive_density_reaches_coprime_six
#print axioms Collatz.MazurPositiveDensityBridge.explicit_positive_density_reaches_not_three_dvd

-- Paper 20 upgrade: MiddleSpacingCover closure (unconditional spacing-7 for R < 2^20088)
#print axioms Collatz.FlatCycles.middleSpacingCover
#print axioms Collatz.FlatCycles.OddCycle.spacing_seven_lt_two_pow_20088
#print axioms Collatz.FlatCycles.OddCycle.spacing_seven_of_effectiveSalikhov

-- Paper 25 upgrade: Certified [5/16, 11/16] first-parity histogram & arc-minimum bounds
#print axioms Collatz.PrescribedContinuations.hand_bound_exact
#print axioms Collatz.PrescribedContinuations.hand_bound_upper
#print axioms Collatz.PrescribedContinuations.exact_headArc_limiting_enclosure
#print axioms Collatz.PrescribedContinuations.upper_headArc_limiting_enclosure
#print axioms Collatz.PrescribedContinuations.firstParity_arc_certificate
#print axioms Collatz.PrescribedContinuations.firstParity_five_sixteenths_exact
#print axioms Collatz.PrescribedContinuations.firstParity_five_sixteenths_upper

-- Paper 20 upgrade: UNCONDITIONAL Effective Salikhov (mu = 32/7) -> all-period thm:amp & thm:spacing
#print axioms Collatz.FlatCycles.effectiveSalikhovInput_unconditional
#print axioms Collatz.FlatCycles.OddCycle.amplitude_unconditional
#print axioms Collatz.FlatCycles.OddCycle.spacing_seven_unconditional

-- Bridge A: Mazur positive density -> Paper 09 unconditional dense range & critical trichotomy
#print axioms Langlands.DirichletCartierRange.mazurPositiveDensityHyp_proved
#print axioms Langlands.DirichletCartierRange.range_sub_cartierOp_dense_unconditional
#print axioms Langlands.DirichletCartierRange.dirichlet_cartier_critical_trichotomy_unconditional
#print axioms Langlands.CartierBasinDistance.collatz_of_cartier_trial_vectors_unconditional

-- Bridge B: P07 ShortcutPair -> Paper 24 unconditional BalancedAbsorptionInput
#print axioms Collatz.FibreEquidistribution.progression_failure_bound_unconditional
#print axioms Collatz.FibreEquidistribution.progression_event_difference_unconditional
#print axioms Collatz.FibreEquidistribution.exists_basin_of_filled_density_unconditional
#print axioms Collatz.FibreEquidistribution.basin_witness_of_prefix_density_unconditional

-- Bridge E: Three-way Syracuse measure unification (Paper 11 = P12 = Tao syracZ)
#print axioms Collatz.SyracuseMeasureBridge.bookLaw_joint_marginal
#print axioms Collatz.SyracuseMeasureBridge.padicLaw_joint_marginal
#print axioms Collatz.SyracuseMeasureBridge.bookLaw_charFn_decay
#print axioms Collatz.SyracuseMeasureBridge.padicLaw_charFn_decay
#print axioms Collatz.SyracuseMeasureBridge.bookLaw_fine_scale_mixing
#print axioms Collatz.SyracuseMeasureBridge.padicLaw_fine_scale_mixing
#print axioms Collatz.SyracuseMeasureBridge.unitReferenceMark_l1_decay

-- Paper 25 upgrade: Certified [17/40, 23/40] on 2,194 of 4,374 classes
#print axioms Collatz.PrescribedContinuations.firstParitySeventeenFortiethsClasses_card
#print axioms Collatz.PrescribedContinuations.firstParity_seventeen_fortieths_exact
#print axioms Collatz.PrescribedContinuations.firstParity_seventeen_fortieths_upper
