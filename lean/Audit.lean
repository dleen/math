import DleenMath

/-!
# Axiom Audit for `DleenMath`

Prints the kernel axiom footprint of the headline theorems in the
standalone formalizations. Every theorem depends strictly on Lean's
standard axioms `{propext, Classical.choice, Quot.sound}` (or a subset thereof).
-/

-- Paper 1: Algebraic Base Complexity & Exact-Overlap Transcendence
#print axioms DleenMath.AlgebraicBaseComplexity.exact_overlap_iff_nonzero_cycle
#print axioms DleenMath.AlgebraicBaseComplexity.no_overlap_of_distinct_mod_P
#print axioms DleenMath.AlgebraicBaseComplexity.no_overlap_of_distinct_mod_Q
#print axioms DleenMath.AlgebraicBaseComplexity.eventually_periodic_of_no_overlap_and_finite_tails
#print axioms DleenMath.AlgebraicBaseComplexity.exists_aperiodic_linear_complexity_common_val_of_overlap
#print axioms DleenMath.AlgebraicBaseComplexity.greedy_rational_not_eventually_periodic
#print axioms DleenMath.AlgebraicBaseComplexity.greedy_complexity_tendsto_infty_of_height_lower

-- Paper 2: Multi-Scale Preimage Rigidity on Compact Abelian Groups
#print axioms DleenMath.MultiScale.MultiScaleRigidityBook.multiScale_full_rigidity
#print axioms DleenMath.MultiScale.MultiScaleRigidityBook.twoScale_four_pillar_rigidity
#print axioms DleenMath.MultiScale.MultiScaleRigidityBook.pure_vs_mixed_fiveSlot_phase_transition
#print axioms DleenMath.MultiScale.MultiScaleDeepBook.compactGroup_multiScale_covering_bound
#print axioms DleenMath.MultiScale.MultiScaleDeepBook.torus_multiScale_dimH_eq_rank
#print axioms DleenMath.MultiScale.MultiScaleDeepBook.multiScale_simultaneous_generic_dimH_eq_one
#print axioms DleenMath.MultiScale.MultiScaleDeepBook.entropyDimension_tendsto_one_of_subpoly_cap
#print axioms DleenMath.MultiScale.MultiScaleDeepBook.entropyDimension_tendsto_one_of_polyLog_frostman
#print axioms DleenMath.MultiScale.MultiScaleDeepBook.twoScale_iterated_preimage_chain
#print axioms DleenMath.MultiScale.MultiScaleDeepBook.cosetFree_twoScale_iterated_inclusion
#print axioms DleenMath.MultiScale.MultiScaleDeepBook.dilates_eventually_meet_of_pushforward_pos
#print axioms DleenMath.MultiScale.MultiScaleDeepBook.b24_twoScale_survivor

-- Paper 3: Exterior Commutators and Centered-Height Packing in Division Towers
#print axioms DleenMath.DivisionTowerBook.eval_surjective_iff_linearIndependent
#print axioms DleenMath.DivisionTowerBook.alternating_eval_surjective_iff
#print axioms DleenMath.DivisionTowerBook.subgroup_eq_top_of_stable_endomorphism
#print axioms DleenMath.DivisionTowerBook.local_rotation_nakayama_endomorphism
#print axioms DleenMath.DivisionTowerBook.unstable_endomorphism_counterexample
#print axioms DleenMath.DivisionTowerBook.greedy_directSum_subspace_bound
#print axioms DleenMath.DivisionTowerBook.lacunary_sign_sum_bounds
#print axioms DleenMath.DivisionTowerBook.height_open_ball_half_subset_sums
#print axioms DleenMath.DivisionTowerBook.card_monoidHom_zmod_pi_le
#print axioms DleenMath.DivisionTowerBook.clustered_points_exponential_division_degree_general
#print axioms DleenMath.DivisionTowerBook.class2_central_surjectivity
#print axioms DleenMath.DivisionTowerBook.abelian_variety_ceiling_degree_bound

-- Paper 13: residual spherical unitarity
#print axioms DleenMath.E7Unitarity.rankOne_symmetric
#print axioms DleenMath.E7Unitarity.isolated_all_real_shifts
#print axioms DleenMath.E7Unitarity.positive_roots_certificate
#print axioms DleenMath.E7Unitarity.replay_sound
#print axioms DleenMath.E7Unitarity.raw_parameter
#print axioms DleenMath.E7Unitarity.accepted_excludes
#print axioms DleenMath.E7Unitarity.face_census
#print axioms DleenMath.E7Unitarity.orbit4_exclusion
#print axioms DleenMath.E7Unitarity.orbit5_exclusion
#print axioms DleenMath.E7Unitarity.orbit7_exclusion
#print axioms DleenMath.E7Unitarity.orbit8_exclusion
#print axioms DleenMath.E7Unitarity.orbit9_exclusion
#print axioms DleenMath.E7Unitarity.orbit12_exclusion
#print axioms DleenMath.E7Unitarity.orbit13_exclusion
#print axioms DleenMath.E7Unitarity.orbit14_exclusion
#print axioms DleenMath.E7Unitarity.orbit15_exclusion
#print axioms DleenMath.E7Unitarity.orbit16_exclusion
#print axioms DleenMath.E7Unitarity.orbit18_exclusion
#print axioms DleenMath.E7Unitarity.orbit19_exclusion
#print axioms DleenMath.E7Unitarity.weyl_append
#print axioms DleenMath.E7Unitarity.coverage_sound
#print axioms DleenMath.E7Unitarity.isolated_orbits
#print axioms DleenMath.E7Unitarity.ambient_opposition_counterexample
#print axioms DleenMath.E7Unitarity.all_reduced_longest
#print axioms DleenMath.E7Unitarity.all_packet_exclusions
#print axioms DleenMath.E7Unitarity.coverage_counts
#print axioms DleenMath.E7Unitarity.component_opposition
#print axioms DleenMath.E7Unitarity.reduced_longest_of_certificate
#print axioms DleenMath.E7Unitarity.closed_cube_face_coverage
#print axioms DleenMath.E7Unitarity.canonical_face_witnesses
#print axioms DleenMath.E7Unitarity.distinct_canonical_faces
#print axioms DleenMath.E7Unitarity.isolated_exclusion
#print axioms DleenMath.E7Unitarity.closed_table_in_cube
#print axioms DleenMath.E7Unitarity.root_level_identity
#print axioms DleenMath.E7Unitarity.arrangement_from_roots
#print axioms DleenMath.E7Unitarity.open_cube_face_coverage
#print axioms DleenMath.E7Unitarity.reflection_space_witnesses
#print axioms DleenMath.E7Unitarity.weyl_conjugation_preserves_quad
#print axioms DleenMath.E7Unitarity.root_vectors_distinct
#print axioms DleenMath.E7Unitarity.gamma_coordinates

-- Paper 14: exceptional residual spherical unitarity
#print axioms DleenMath.ExceptionalUnitarity.rankOne9_symmetric
#print axioms DleenMath.ExceptionalUnitarity.replay9_sound
#print axioms DleenMath.ExceptionalUnitarity.checkRefl9_sound
#print axioms DleenMath.ExceptionalUnitarity.permStep_symmetric
#print axioms DleenMath.ExceptionalUnitarity.replayLineFin_sound
#print axioms DleenMath.ExceptionalUnitarity.negative_of_replayLineFin
#print axioms DleenMath.ExceptionalUnitarity.psd_of_rankOne_sum
#print axioms DleenMath.ExceptionalUnitarity.positive_e8_sl9_certificate
#print axioms DleenMath.ExceptionalUnitarity.all_active_systems_valid
#print axioms DleenMath.ExceptionalUnitarity.checkRootLine_sound
#print axioms DleenMath.ExceptionalUnitarity.e8_a7_bypass_showcase
#print axioms DleenMath.ExceptionalUnitarity.e8_a7_inner_all_2269_exclusions
#print axioms DleenMath.ExceptionalUnitarity.e8_a7_outer_all_531_exclusions
#print axioms DleenMath.ExceptionalUnitarity.exceptional_root_systems_valid
#print axioms DleenMath.ExceptionalUnitarity.all_23_maximal_gradings
#print axioms DleenMath.ExceptionalUnitarity.e6_e7_alcove_bounds
#print axioms DleenMath.ExceptionalUnitarity.e8_e7_contact_and_controls
#print axioms DleenMath.ExceptionalUnitarity.e8_d7_halfspin_control

-- Paper 2 upgrade: forward core, closure, and B144/B288 circle witnesses
#print axioms DleenMath.MultiScale.ForwardCoreAndThin.survivor_closure
#print axioms DleenMath.MultiScale.ForwardCoreAndThin.survivor_iff_image_compl
#print axioms DleenMath.MultiScale.ForwardCoreAndThin.forwardCore_survivor
#print axioms DleenMath.MultiScale.ForwardCoreAndThin.forwardCore_nonempty
#print axioms DleenMath.MultiScale.ForwardCoreAndThin.forwardCore_intersection
#print axioms DleenMath.MultiScale.ForwardCoreAndThin.b144_twoScale_survivor
#print axioms DleenMath.MultiScale.ForwardCoreAndThin.b288_twoScale_survivor
#print axioms DleenMath.MultiScale.ForwardCoreAndThin.volume_B144
#print axioms DleenMath.MultiScale.ForwardCoreAndThin.volume_B288
#print axioms DleenMath.MultiScale.ForwardCoreAndThin.circle_witness_measure_order

-- Paper 8 upgrade: arbitrary-class diagonal-subgroup carrier capacity
#print axioms DleenMath.CarrierCapacity.fixedFrac_eq_zero_of_no_capture
#print axioms DleenMath.CarrierCapacity.fixedFrac_eq_inv_classCard_of_unique_capture
#print axioms DleenMath.CarrierCapacity.fixedFrac_le_inv_classCard
#print axioms DleenMath.CarrierCapacity.exists_max_carrier_capacity
#print axioms DleenMath.CarrierCapacity.exists_max_carrier_capacity_of_unique_capture
#print axioms DleenMath.CarrierCapacity.diagonal_fixed_card_of_mem
#print axioms DleenMath.CarrierCapacity.diagonal_fixed_card_of_not_mem
#print axioms DleenMath.CarrierCapacity.simply_laced_exponents
#print axioms DleenMath.CarrierCapacity.kneser_three_capacity
#print axioms DleenMath.CarrierCapacity.kneser_three_capacity_values

-- Paper 11 upgrade: non-concave spectrum disproof & peak-scaling scalar checks
#print axioms DleenMath.SyracuseSpectrumBridge.peak_scaling_short_clock
#print axioms DleenMath.SyracuseSpectrumBridge.peak_scaling_long_clock
#print axioms DleenMath.SyracuseSpectrumBridge.peak_scaling_parameter_range
#print axioms DleenMath.SyracuseSpectrumBridge.depth_eight_short_clock
#print axioms DleenMath.SyracuseSpectrumBridge.depth_eight_long_clock
#print axioms DleenMath.SyracuseSpectrumBridge.spectrum_alphaC
#print axioms DleenMath.SyracuseSpectrumBridge.deriv_spectrum_alphaC
#print axioms DleenMath.SyracuseSpectrumBridge.strictConcaveOn_spectrum
#print axioms DleenMath.SyracuseSpectrumBridge.spectrum_lt_tangent
#print axioms DleenMath.SyracuseSpectrumBridge.spectrum_tendsto_from_below
#print axioms DleenMath.SyracuseSpectrumBridge.spectrum_one_lt
#print axioms DleenMath.SyracuseSpectrumBridge.spectrum_endpoint_gap

-- Paper 2 upgrade: matrix torus, dyadic Frostman, capacities, thin binomial bound, forced loops
#print axioms DleenMath.MultiScale.FrostmanAndCapacity.torus_matrix_multiScale_covering_bound
#print axioms DleenMath.MultiScale.FrostmanAndCapacity.torus_matrix_multiScale_dimH_eq_rank
#print axioms DleenMath.MultiScale.FrostmanAndCapacity.exists_polyLog_frostman_measure
#print axioms DleenMath.MultiScale.FrostmanAndCapacity.logPotential_bdd_of_polyLog_frostman
#print axioms DleenMath.MultiScale.FrostmanAndCapacity.rieszPotential_bdd_of_polyLog_frostman
#print axioms DleenMath.MultiScale.FrostmanAndCapacity.multiScale_unconditional_entropyDimension
#print axioms DleenMath.MultiScale.FrostmanAndCapacity.vanishing_return_of_weak_tendsto_null
#print axioms DleenMath.MultiScale.ThinAndForcedLoops.thin_survivor_fibre_card_ge_choose
#print axioms DleenMath.MultiScale.ThinAndForcedLoops.circle_thin_survivor_cell_count_ge_choose
#print axioms DleenMath.MultiScale.ThinAndForcedLoops.ff_survivor_cylinder_covering_bound
#print axioms DleenMath.MultiScale.ThinAndForcedLoops.ff_survivor_uncountable
#print axioms DleenMath.MultiScale.ThinAndForcedLoops.ff_thin_survivor_cell_count_ge_choose
#print axioms DleenMath.MultiScale.ThinAndForcedLoops.forced_return_loops_full_cylinder
#print axioms DleenMath.MultiScale.ThinAndForcedLoops.s7_subsurvivor_measure_ge

-- Paper 01 completion: AlgebraicBaseComplexityExtra
#print axioms DleenMath.AlgebraicBaseComplexity.decoded_finite_powered_catalogue
#print axioms DleenMath.AlgebraicBaseComplexity.branching_and_arc_count_le
#print axioms DleenMath.AlgebraicBaseComplexity.exists_small_complexity_increment

-- Paper 02 completion: CriticalMeasure (H^{h_k}(B) = ∞ and divergence)
#print axioms DleenMath.MultiScale.CriticalMeasure.General.survivor_arbitrarily_small_critical_caps
#print axioms DleenMath.MultiScale.CriticalMeasure.General.survivor_infinite_criticalHausdorffMeasure
#print axioms DleenMath.MultiScale.CriticalMeasure.General.multiScale_infinite_criticalHausdorffMeasure
#print axioms DleenMath.MultiScale.CriticalMeasure.General.multiScale_infinite_critical_measure_and_divergence

-- Paper 04: Generalized Collatz Complexity
#print axioms DleenMath.GeneralizedCollatzComplexity.rauzy_complexity_averaging
#print axioms DleenMath.GeneralizedCollatzComplexity.shortcut_iterate_lt_mul_three_pow
#print axioms DleenMath.GeneralizedCollatzComplexity.single_clock_shadow_reaches_one

-- Paper 06: Overlapping Kummer Towers
#print axioms DleenMath.OverlappingKummerTowers.crossing_row_classification
#print axioms DleenMath.OverlappingKummerTowers.ownerExponentMatrix_minors_unimodular
#print axioms DleenMath.OverlappingKummerTowers.quadratic_exterior_rank_lower_bound
#print axioms DleenMath.OverlappingKummerTowers.smith_elementary_divisor_propagation

-- Paper 07: Clustered Points in Division Fields
#print axioms DleenMath.ClusteredDivisionFields.derived_depth_kummer_descent
#print axioms DleenMath.ClusteredDivisionFields.common_scalar_cube_factorization
#print axioms DleenMath.ClusteredDivisionFields.plus_point_collinearity
#print axioms DleenMath.ClusteredDivisionFields.linear_receiver_dimension_bound

-- Paper 08 completion: Heisenberg Carrier Bills
#print axioms DleenMath.HeisenbergCarrierBills.heis3_center_eq_commutator
#print axioms DleenMath.HeisenbergCarrierBills.example_31_bill
#print axioms DleenMath.HeisenbergCarrierBills.c9_not_bipartite
#print axioms DleenMath.HeisenbergCarrierBills.c9_independence_number_le_four

-- Paper 17: Weighted Division Consecutive Flags
#print axioms DleenMath.WeightedDivisionFlags.full_prefix_savings
#print axioms DleenMath.WeightedDivisionFlags.paper_logarithmic_budget
#print axioms DleenMath.WeightedDivisionFlags.quadratic_support_log_bound

-- Paper 18: Exact Interval Endpoints and Near Repetitions
#print axioms DleenMath.IntervalEndpoints.four_thirds_balanced_height_main
#print axioms DleenMath.IntervalEndpoints.collision_bound_with_sparse_fillings_two
#print axioms DleenMath.IntervalEndpoints.sparse_boundary_grid_moment_two

-- Paper 22: Polynomial Collatz Negative Drift
#print axioms DleenMath.NegativeHaarDrift.Completion.same_residue_expansion
#print axioms DleenMath.NegativeHaarDrift.odd_prime_linear_bound

-- Paper 26: Extremal Lattice Skewness in Binary Windows
#print axioms DleenMath.LatticeSkewness.primeBaseHankel_nullity
#print axioms DleenMath.LatticeSkewness.primeBaseHankel_kernel_lower

-- Paper 18 round-2 upgrades: lem:oddcount-two-gaps, Morse products & Mahler certificates
#print axioms DleenMath.IntervalEndpoints.oddcount_two_gaps
#print axioms DleenMath.IntervalEndpoints.paired_morse_value_rational_iff
#print axioms DleenMath.IntervalEndpoints.morse_eventually_plus_integer_excluded
#print axioms DleenMath.IntervalEndpoints.mahler_minus_coefficient_certificate

-- Paper 26 round-2 upgrades: PrefixBridge, CompositeUpper, MarkerPolynomial, Primitivity, HankelMinimum
#print axioms DleenMath.LatticeSkewness.prefixEdit_finrank
#print axioms DleenMath.LatticeSkewness.extremalDistance_upper_of_squarefree
#print axioms DleenMath.LatticeSkewness.markerPolynomial_separable
#print axioms DleenMath.LatticeSkewness.distinctWindows_primitive
#print axioms DleenMath.LatticeSkewness.hankelKernelMinimum_attained

-- Paper 01 UNCONDITIONAL Schmidt Subspace Theorem & Adamczewski-Bugeaud complexity transcendence
#print axioms DleenMath.AlgebraicBaseComplexity.schmidtProduct_eq_approxProd
#print axioms DleenMath.AlgebraicBaseComplexity.rawSchmidtSubspaceTheorem
#print axioms DleenMath.AlgebraicBaseComplexity.rawSchmidt_frequently_linear_relation_unconditional
#print axioms DleenMath.AlgebraicBaseComplexity.rawSchmidt_eventually_linear_relation_unconditional
#print axioms DleenMath.AlgebraicBaseComplexity.rawSchmidt_not_eventually_small_of_independent_unconditional
#print axioms DleenMath.AlgebraicBaseComplexity.tendsto_factorComplexity_div_atTop

-- Effective Laurent 2-log bound & qualitative Baker (BakerLean + BakerLinearForms)
#print axioms DleenMath.EffectiveTwoLog.linear_form_lower_bound
#print axioms DleenMath.EffectiveTwoLog.algebraic_linear_form_ne_zero
#print axioms DleenMath.EffectiveTwoLog.log_three_div_log_two_transcendental
#print axioms DleenMath.EffectiveTwoLog.two_pow_sub_three_pow_bound
#print axioms DleenMath.EffectiveTwoLog.two_pow_sub_three_pow_small
#print axioms DleenMath.EffectiveTwoLog.two_pow_sub_three_pow_at_most_two

-- Paper 18 Nishioka k-Mahler & complexity-transcendence upgrades
#print axioms DleenMath.IntervalEndpoints.thueMorseSeries_is_twoMahler
#print axioms DleenMath.IntervalEndpoints.thueMorseSeries_transcendental
#print axioms DleenMath.IntervalEndpoints.thueMorseProduct_reciprocal_transcendental
#print axioms DleenMath.IntervalEndpoints.morseProduct_reciprocal_transcendental
#print axioms DleenMath.IntervalEndpoints.pairedMorseValue_reciprocal_transcendental
#print axioms DleenMath.IntervalEndpoints.morse_bounded_integer_excluded

-- Bridge D & Paper 18 unconditional moving-start + Paper 01 coherence reductions
#print axioms DleenMath.SubspaceBilu.integer_subspace_theorem
#print axioms DleenMath.IntervalEndpoints.sparseCongruenceInput_unconditional
#print axioms DleenMath.IntervalEndpoints.moving_start_unconditional
#print axioms DleenMath.IntervalEndpoints.eventually_many_local_changes_unconditional
#print axioms DleenMath.AlgebraicBaseComplexity.coherence_of_eventuallyPeriodic
#print axioms DleenMath.AlgebraicBaseComplexity.subspaceCoherenceInput_iff_aperiodic
#print axioms DleenMath.AlgebraicBaseComplexity.no_overlap_iff_low_complexity_transcendence_unconditional_integerBase

-- Paper 22 upgrade: full symbolic 2^k-ladder (thm:ladder for all M = 2^k >= 16)
#print axioms DleenMath.NegativeHaarDrift.SymbolicLadder.ladder
#print axioms DleenMath.NegativeHaarDrift.SymbolicLadder.ladder_divergence
#print axioms DleenMath.NegativeHaarDrift.SymbolicLadder.ladder_orbit_injective
