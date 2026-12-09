import Langlands.AbcCircuitBounds
import Langlands.AbcCycleCubeAndVojta
import Langlands.AbcHeight1GapChain

/-!
# Axiom Audit for Conditional abc / Vojta Collatz Modules (Paper 30)

Kept strictly separate from AuditCollatzSuites.lean so that unconditional
formalizations remain separated from theorems whose statements explicitly take
NaturalInequalityAt, AbcInequality, or a multi-term Vojta inequality as a
hypothesis. None of these modules introduces any custom axiom.
-/

-- Langlands.AbcCircuitBounds (23 exported theorems)
#print axioms Langlands.AbcCircuitBounds.abcBase_sq
#print axioms Langlands.AbcCircuitBounds.abcBase_gt_one
#print axioms Langlands.AbcCircuitBounds.abcBase_lt_alpha
#print axioms Langlands.AbcCircuitBounds.abcConst_pos
#print axioms Langlands.AbcCircuitBounds.abcShift_pos
#print axioms Langlands.AbcCircuitBounds.abc_base_lt_13_10
#print axioms Langlands.AbcCircuitBounds.abc_twoRun_cofactor_bound
#print axioms Langlands.AbcCircuitBounds.abc_twoRun_slope_collapse
#print axioms Langlands.AbcCircuitBounds.abc_twoCircuit_height_contraction
#print axioms Langlands.AbcCircuitBounds.abc_circuitRise_le
#print axioms Langlands.AbcCircuitBounds.geom_sum_abcBase
#print axioms Langlands.AbcCircuitBounds.abc_syracuse_clock_excess
#print axioms Langlands.AbcCircuitBounds.abc_open_circuit_effective_K_bound
#print axioms Langlands.AbcCircuitBounds.abc_positive_window_emptiness
#print axioms Langlands.AbcCircuitBounds.abc_syracuse_clock_excess_of_statement
#print axioms Langlands.AbcCircuitBounds.abc_sqrt_alpha_sharp_control
#print axioms Langlands.AbcCircuitBounds.abc_cycle_gap_bound
#print axioms Langlands.AbcCircuitBounds.RadicalBounds.abc_twoRun_radical_bound
#print axioms Langlands.AbcCircuitBounds.RadicalBounds.abc_record_step_radical_floor
#print axioms Langlands.AbcCircuitBounds.RadicalBounds.abc_bounded_radical_cycle_bound
#print axioms Langlands.AbcCircuitBounds.RadicalBounds.abc_no_bounded_radical_escape
#print axioms Langlands.AbcCircuitBounds.conic_threeCircuit_identities
#print axioms Langlands.AbcCircuitBounds.conic_threeCircuit_height_bound

-- Langlands.AbcCycleCubeAndVojta (11 exported theorems)
#print axioms Langlands.AbcCycleCubeAndVojta.rad_cube_mul_cubePart_sq_dvd
#print axioms Langlands.AbcCycleCubeAndVojta.log_naturalRadical_le_sub_cubePart
#print axioms Langlands.AbcCycleCubeAndVojta.abc_syracuseStep_cubePart_bound
#print axioms Langlands.AbcCycleCubeAndVojta.abc_cycle_cube_debt_le
#print axioms Langlands.AbcCycleCubeAndVojta.abc_cycle_visible_bill_ge
#print axioms Langlands.AbcCycleCubeAndVojta.cycle_prime_count_le_budget
#print axioms Langlands.AbcCycleCubeAndVojta.abc_cycle_visible_primes_ge
#print axioms Langlands.AbcCycleCubeAndVojta.abc_cycle_visible_primes_of_statement
#print axioms Langlands.AbcCycleCubeAndVojta.multiCircuit_telescoping_identity
#print axioms Langlands.AbcCycleCubeAndVojta.vojta_multiCircuit_height_collapse
#print axioms Langlands.AbcCycleCubeAndVojta.linear_logHeight_growth_survives_all_finite_r

-- Langlands.AbcHeight1GapChain (7 exported theorems)
#print axioms Langlands.AbcHeight1GapChain.gcd_eq_natAbs_of_small_force
#print axioms Langlands.AbcHeight1GapChain.abc_compressed_transition_general
#print axioms Langlands.AbcHeight1GapChain.abc_compressed_transition_small_force
#print axioms Langlands.AbcHeight1GapChain.abc_gap_chain_general_bound
#print axioms Langlands.AbcHeight1GapChain.abc_gap_chain_small_force_bound
#print axioms Langlands.AbcHeight1GapChain.abc_gap_chain_E_lower
#print axioms Langlands.AbcHeight1GapChain.abc_gap_chain_doubling_of_statement
