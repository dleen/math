import DleenCollatz.WholeDescentBenford.Analytic
import Collatz.RhinExplicit.ImprovedExplicit

/-!
# Unconditional exponent-ten input

This uses the in-tree explicit certificate. It does not supply an inhabitant of
`Rhin7616Input`, which retains the paper's sharper external obligation.
-/

namespace Collatz.WholeDescentBenford

set_option maxRecDepth 20000
set_option exponentiation.threshold 2048
set_option maxHeartbeats 1200000

open Finset Erdos1135.NumberTheory.Rhin
open scoped Classical

set_option exponentiation.threshold 2048 in
/-- The in-tree exponent ten, extended to all nonzero integer coefficient pairs
by doubling the pair before applying the height-at-least-two certificate. -/
theorem linear_form_ten (u a : ℤ) (hu : u ≠ 0) :
    1 ≤ (2 : ℝ) ^ 825 * ((max u.natAbs a.natAbs : ℕ) : ℝ) ^ 10 *
      |(u : ℝ) * Real.log 2 - a * Real.log 3| := by
  have hheight : 2 ≤ linearFormHeight (2 * u) (-(2 * a)) := by
    have huabs : 1 ≤ u.natAbs := Int.natAbs_pos.mpr hu
    simp only [linearFormHeight, Int.natAbs_mul, Int.natAbs_neg, (show (2 : ℤ).natAbs = 2 from rfl)]
    omega
  have hh : linearFormHeight (2 * u) (-(2 * a)) = 2 * max u.natAbs a.natAbs := by
    simp only [linearFormHeight, Int.natAbs_mul, Int.natAbs_neg, (show (2 : ℤ).natAbs = 2 from rfl)]
    omega
  have h := RhinExplicit.rhinExplicit10_unitLcm_pow_two 0 (2 * u) (-(2 * a)) hheight
  have hf : linearForm 0 (2 * u) (-(2 * a)) =
      2 * ((u : ℝ) * Real.log 2 - a * Real.log 3) := by
    simp only [linearForm, Int.cast_zero, Int.cast_mul, Int.cast_ofNat, Int.cast_neg]
    ring
  rw [hh, hf, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  convert h using 1
  push_cast
  ring

/-- A positive absolute constant for rotation-distance lower bounds. -/
noncomputable def rotationTenConstant : ℝ :=
  1 + (2 : ℝ) ^ 825 * Real.log 3

theorem rotationTenConstant_pos : 0 < rotationTenConstant := by
  unfold rotationTenConstant
  positivity

theorem rotationTenConstant_ge_one : 1 ≤ rotationTenConstant := by
  unfold rotationTenConstant
  exact le_add_of_nonneg_right (by positivity)

attribute [irreducible] rotationTenConstant

/-- A uniform exponent-ten lower bound for all signed multiples through `2H`.
The arbitrary integer is handled too; it need not be a nearest integer. -/
theorem rotation_ten_lower (H : ℕ) (hH : 0 < H)
    (u : ℤ) (hu : u ≠ 0) (huH : u.natAbs ≤ 2 * H) (a : ℤ) :
    1 / (rotationTenConstant * (3 * (H : ℝ)) ^ 10) ≤
      |(u : ℝ) * Real.logb 3 2 - a| := by
  have hHreal : (1 : ℝ) ≤ H := by exact_mod_cast hH
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hω : 0 ≤ Real.logb 3 2 ∧ Real.logb 3 2 ≤ 1 := by
    constructor
    · exact Real.logb_nonneg (by norm_num) (by norm_num)
    · rw [Real.logb, div_le_one hlog3]
      exact Real.log_le_log (by norm_num) (by norm_num)
  have hpow : (1 : ℝ) ≤ (3 * (H : ℝ)) ^ 10 := one_le_pow₀ (by linarith)
  have hK := rotationTenConstant_ge_one
  have hden : 0 < rotationTenConstant * (3 * (H : ℝ)) ^ 10 := by
    exact mul_pos rotationTenConstant_pos (pow_pos (by linarith) _)
  by_cases hfar : 1 ≤ |(u : ℝ) * Real.logb 3 2 - a|
  · apply le_trans _ hfar
    exact (div_le_one hden).mpr (one_le_mul_of_one_le_of_one_le hK hpow)
  have huR : |(u : ℝ)| ≤ 2 * (H : ℝ) := by
    have h : (u.natAbs : ℝ) ≤ 2 * (H : ℝ) := by exact_mod_cast huH
    simpa only [Nat.cast_natAbs, Int.cast_abs] using h
  have hnear : |(a : ℝ)| ≤ 3 * (H : ℝ) := by
    have htriangle := abs_add_le ((a : ℝ) - (u : ℝ) * Real.logb 3 2)
      ((u : ℝ) * Real.logb 3 2)
    have hprod : |(u : ℝ) * Real.logb 3 2| ≤ 2 * (H : ℝ) := by
      rw [abs_mul, abs_of_nonneg hω.1]
      exact (mul_le_mul_of_nonneg_left hω.2 (abs_nonneg _)).trans (by simpa using huR)
    rw [sub_add_cancel, abs_sub_comm] at htriangle
    linarith
  have hheight : ((max u.natAbs a.natAbs : ℕ) : ℝ) ≤ 3 * (H : ℝ) := by
    rw [Nat.cast_max]
    apply max_le
    · have h : (u.natAbs : ℝ) = |(u : ℝ)| := by rw [Nat.cast_natAbs, Int.cast_abs]
      rw [h]
      linarith
    · simpa only [Nat.cast_natAbs, Int.cast_abs] using hnear
  have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ (max u.natAbs a.natAbs : ℕ)) hheight 10
  have hlinear := linear_form_ten u a hu
  have hform : |(u : ℝ) * Real.log 2 - a * Real.log 3| =
      Real.log 3 * |(u : ℝ) * Real.logb 3 2 - a| := by
    calc
      _ = |Real.log 3 * ((u : ℝ) * Real.logb 3 2 - a)| := by
        congr 1
        rw [Real.logb]
        field_simp [hlog3.ne']
      _ = _ := by rw [abs_mul, abs_of_pos hlog3]
  rw [hform] at hlinear
  apply (div_le_iff₀ hden).mpr
  have hm := mul_le_mul_of_nonneg_right hp
    (by positivity : 0 ≤ (2 : ℝ) ^ 825 * Real.log 3 * |(u : ℝ) * Real.logb 3 2 - a|)
  have hlin : 1 ≤ ((2 : ℝ) ^ 825 * Real.log 3) *
      ((3 * (H : ℝ)) ^ 10 * |(u : ℝ) * Real.logb 3 2 - a|) := by
    apply hlinear.trans
    convert hm using 1 <;> ring
  apply hlin.trans
  rw [rotationTenConstant]
  have h := mul_le_mul_of_nonneg_right
    (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1) :
      (2 : ℝ) ^ 825 * Real.log 3 ≤ 1 + (2 : ℝ) ^ 825 * Real.log 3)
    (mul_nonneg (pow_nonneg (by positivity : (0 : ℝ) ≤ 3 * H) 10) (abs_nonneg ((u : ℝ) * Real.logb 3 2 - a)))
  convert h using 1; ring

/-- Unconditional harmonic small-divisor sum for the matched base-three rotation. -/
theorem rotation_ten_small_divisors (H : ℕ) (hH : 0 < H) :
    ∑ h ∈ Icc 1 H, 1 / rotationDistance (Real.logb 3 2) h ≤
      rotationTenConstant * (3 * (H : ℝ)) ^ 10 * (1 + Real.log H) := by
  have hHr : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have hpos : 0 < 1 / (rotationTenConstant * (3 * (H : ℝ)) ^ 10) :=
    one_div_pos.mpr (mul_pos rotationTenConstant_pos (pow_pos (by positivity) _))
  have h := small_divisor_sum (Real.logb 3 2) _ H hpos (rotation_ten_lower H hH)
  simpa only [one_div_one_div] using h

end Collatz.WholeDescentBenford
