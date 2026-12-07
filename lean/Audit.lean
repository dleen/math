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
