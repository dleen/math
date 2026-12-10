import Langlands.DyadicSpinAcceptability
import Langlands.ExteriorCubeConverse
import Langlands.TwoLevelWeightBZSV
import Langlands.WhittakerTwistedBZSV
import Langlands.HypersurfaceConstant
import Langlands.FixedFlagTwistedGerms
import Langlands.AllRankSpinAcceptability

/-!
# Axiom Audit for Newly Formalized Langlands Preprints (Papers 27, 28, 29, 31, 32, 33, 34)

Every audited theorem depends strictly on Lean's standard axioms
`{propext, Classical.choice, Quot.sound}` (or a subset thereof).
Deep automorphic, geometric, or p-adic inputs appear only as explicit hypothesis
structures/parameters, never as custom axioms.
-/

-- Paper 27: Dyadic Parameters for Spin(7) and Elementwise Conjugacy in Spin(8)
#print axioms DyadicSpinAcceptability.Spin7.clifford_square
#print axioms DyadicSpinAcceptability.Spin7.clifford_anticommute
#print axioms DyadicSpinAcceptability.Spin7.clifford_volume
#print axioms DyadicSpinAcceptability.Spin7.spin_order
#print axioms DyadicSpinAcceptability.Spin7.vector_order
#print axioms DyadicSpinAcceptability.Spin7.local_conjugacy
#print axioms DyadicSpinAcceptability.Spin7.no_global_twist
#print axioms DyadicSpinAcceptability.Polynomial.exact_quartic
#print axioms DyadicSpinAcceptability.Polynomial.degree24_norm_identity
#print axioms DyadicSpinAcceptability.Structure.discrete_stable_typeIIIb
#print axioms DyadicSpinAcceptability.Structure.stable_weil_iff_dyadic
#print axioms DyadicSpinAcceptability.Structure.dyadic_typeII_unbounded
#print axioms DyadicSpinAcceptability.Spin8.parity_sign_exhaustion
#print axioms DyadicSpinAcceptability.Spin8.locallyConjugate_iff_characters
#print axioms DyadicSpinAcceptability.Spin8.CliffordModel.inclusion_range_order
#print axioms DyadicSpinAcceptability.Spin8.CliffordModel.three_values_collision
#print axioms DyadicSpinAcceptability.Spin8.CliffordModel.absolutely_irreducible
#print axioms DyadicSpinAcceptability.Spin8.CliffordModel.sign_partner
#print axioms DyadicSpinAcceptability.Spin8.CliffordModel.surjective_center_partner
#print axioms DyadicSpinAcceptability.Spin8.CliffordModel.exterior_partner
#print axioms DyadicSpinAcceptability.Spin8.CliffordModel.exterior_inequivalent_to_central
#print axioms DyadicSpinAcceptability.Torus.denominator_four
#print axioms DyadicSpinAcceptability.Torus.denominator_six
#print axioms DyadicSpinAcceptability.Torus.denominator_eight

-- Paper 28: Exterior-Cube Pole Bounds for GL₈, Ad(GL₃) Converse, and PGSO₈ Transfer
#print axioms Langlands.ExteriorCubeConverse.shapeSet_card
#print axioms Langlands.ExteriorCubeConverse.boundOf_eq_card_iff
#print axioms Langlands.ExteriorCubeConverse.theoremA_le
#print axioms Langlands.ExteriorCubeConverse.theoremA_equality
#print axioms Langlands.ExteriorCubeConverse.Attainment.shape_8
#print axioms Langlands.ExteriorCubeConverse.Attainment.shape_233
#print axioms Langlands.ExteriorCubeConverse.FourPlanes.saturation_pattern
#print axioms Langlands.ExteriorCubeConverse.Hessian.involution_has_fixed_line
#print axioms Langlands.ExteriorCubeConverse.Converses.theoremD
#print axioms Langlands.ExteriorCubeConverse.Roots.d4_roots_complete
#print axioms Langlands.ExteriorCubeConverse.Satake.exponent_bound
#print axioms Langlands.ExteriorCubeConverse.Satake.theoremC
#print axioms Langlands.ExteriorCubeConverse.Satake.theoremB_automorphy

-- Paper 29: Two-Level Weight Connectivity, BZSV §4.3, and Vogan Orbit Dimension
#print axioms Langlands.TwoLevelWeightBZSV.SlTwoString.finrank_map_F
#print axioms Langlands.TwoLevelWeightBZSV.SlTwoString.finrank_map_E
#print axioms Langlands.TwoLevelWeightBZSV.WeightRep.graph_connected
#print axioms Langlands.TwoLevelWeightBZSV.WeightRep.twoLevel_connected
#print axioms Langlands.TwoLevelWeightBZSV.Cut.cut_maximal
#print axioms Langlands.TwoLevelWeightBZSV.Cut.selfDual_symplectic
#print axioms Langlands.TwoLevelWeightBZSV.AdjParam.orbitDim_add_stab
#print axioms Langlands.TwoLevelWeightBZSV.PyasetskiiSO.so6_strict
#print axioms Langlands.TwoLevelWeightBZSV.PyasetskiiSO.so5_strict
#print axioms Langlands.TwoLevelWeightBZSV.KVS.K8_ok
#print axioms Langlands.TwoLevelWeightBZSV.KVS.K17_ok
#print axioms Langlands.TwoLevelWeightBZSV.KVS.K21_ok

-- Paper 31: Abstract Two-Level Weight Cuts & Whittaker-Twisted BZSV
#print axioms Langlands.WhittakerTwistedBZSV.CutData.crossing_signs
#print axioms Langlands.WhittakerTwistedBZSV.action_left
#print axioms Langlands.WhittakerTwistedBZSV.action_right
#print axioms Langlands.WhittakerTwistedBZSV.WhittakerInput.half_sep
#print axioms Langlands.WhittakerTwistedBZSV.boundary_support
#print axioms Langlands.WhittakerTwistedBZSV.theorem_C
#print axioms Langlands.WhittakerTwistedBZSV.so7_theoremA

-- Paper 32: Two-Sided Sharpening of Chenevier's Hypersurface Constant
#print axioms Langlands.HypersurfaceConstant.sweeps_checked
#print axioms Langlands.HypersurfaceConstant.theorem_B_even
#print axioms Langlands.HypersurfaceConstant.theorem_C_odd
#print axioms Langlands.HypersurfaceConstant.theorem_C_even
#print axioms Langlands.HypersurfaceConstant.jacobian_recurrence
#print axioms Langlands.HypersurfaceConstant.cubic_control_2577
#print axioms Langlands.HypersurfaceConstant.cubic_control_2250
#print axioms Langlands.HypersurfaceConstant.witness_exact_rank
#print axioms Langlands.HypersurfaceConstant.witness_ratio
#print axioms Langlands.HypersurfaceConstant.theorem_D_witness
#print axioms Langlands.HypersurfaceConstant.theorem_D_catalog_lower

-- Paper 33: Fixed-Flag Twisted Character Germs, Bi-Torsor Collapse, and GL₅ Speh Quotient
#print axioms FixedFlagTwistedGerms.twistedFlag_fixed_iff_isotropic
#print axioms FixedFlagTwistedGerms.det_eq_one_of_stabilizes_lagrangian
#print axioms FixedFlagTwistedGerms.TwistedDescentData.flags_formula
#print axioms FixedFlagTwistedGerms.TwistedDescentData.ordinary_formula
#print axioms FixedFlagTwistedGerms.even_pair_collapse_through_GL14
#print axioms FixedFlagTwistedGerms.odd_pair_collapse_exists
#print axioms FixedFlagTwistedGerms.no_full_degree_pure_pair
#print axioms FixedFlagTwistedGerms.FiniteField.fibre_counts
#print axioms FixedFlagTwistedGerms.FiniteField.check_flags_dimension_five
#print axioms FixedFlagTwistedGerms.SpehGermData.wavefront_eq
#print axioms FixedFlagTwistedGerms.arthur_partition_speh

-- Paper 34: All-Rank Acceptability for Spin(n), GSpin(n), and Exceptional Groups
#print axioms AllRankSpinAcceptability.fiberEquiv_base
#print axioms AllRankSpinAcceptability.Jordan.orientation_iff_odd_block
#print axioms AllRankSpinAcceptability.Jordan.so6_sign_control
#print axioms AllRankSpinAcceptability.Cycles.dyadic_cycle_products
#print axioms AllRankSpinAcceptability.Certificates.q7_alternate_all_eight_cosets
#print axioms AllRankSpinAcceptability.Certificates.q7_affine_negative_control
#print axioms AllRankSpinAcceptability.CliffordCertificates.spin8_clifford_relations
#print axioms AllRankSpinAcceptability.Existence.master_existence_table
#print axioms AllRankSpinAcceptability.Exceptional.ordered_pair_conjugacy
#print axioms AllRankSpinAcceptability.Exceptional.no_ordered_triple_conjugacy
#print axioms AllRankSpinAcceptability.Vogan.proper_exchange_root_vectors

-- Bridge C: Paper 29 WeightRep -> Paper 31 Constituent & linear crossing isomorphism
#print axioms Langlands.WhittakerTwistedBZSV.WeightRepBridge.crossing_linear
#print axioms Langlands.WhittakerTwistedBZSV.WeightRepBridge.crossing_block
#print axioms Langlands.WhittakerTwistedBZSV.WeightRepBridge.theoremA_ofWeightRep

-- Bridge F: Paper 27 <-> Paper 34 unified conjugacy & fiber quotient
#print axioms AllRankSpinAcceptability.Spin27Bridge.globallyConjugate_iff
#print axioms AllRankSpinAcceptability.Spin27Bridge.unacceptable_iff_fiber
#print axioms AllRankSpinAcceptability.Spin27Bridge.unacceptable_iff_nontrivial_quotient
