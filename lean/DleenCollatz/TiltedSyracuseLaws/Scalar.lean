import Mathlib
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-!
# P12: Scalar

Adapted from the author's `N03ScalarCertificate` development, with local dependencies
and namespace. This module proves the finite/scalar statements independently of
the construction of the stationary 3-adic law. Checked on Lean/Mathlib 4.36.0.
-/

noncomputable section
open MeasureTheory

namespace Collatz.TiltedSyracuseLaws.Scalar

theorem log_two_lower : (6931 / 10000 : ℝ) < Real.log 2 := by
  have h := Real.sum_range_le_log_div (x := (1 / 3 : ℝ))
    (by norm_num) (by norm_num) 4
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem log_two_upper : Real.log 2 < (693148 / 1000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1 / 3 : ℝ))
    (by norm_num) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem log_three_lower : (1098612 / 1000000 : ℝ) < Real.log 3 := by
  have h := Real.sum_range_le_log_div (x := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) 10
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem log_three_upper : Real.log 3 < (10987 / 10000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1 / 2 : ℝ))
    (by norm_num) (by norm_num) 8
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem log_conductor_upper : Real.log (51 / 20 : ℝ) < (9361 / 10000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (31 / 71 : ℝ))
    (by norm_num) (by norm_num) 10
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem entropy_surplus_lower : (115 / 100 : ℝ) < 4 * Real.log (4 / 3 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1 / 7 : ℝ))
    (by norm_num) (by norm_num) 2
  norm_num [Finset.sum_range_succ] at h
  linarith

/-- E6.3, including the strict rounding margin. -/
theorem prefix_exponent_margin :
    (1 / 200 : ℝ) < (51 / 20 : ℝ) * Real.log 3 -
      (201 / 50 : ℝ) * Real.log 2 - (1 / 100 : ℝ) := by
  linarith [log_three_lower, log_two_upper]

/-- Closed-form value for the integral of the single linear majorant. -/
def linearIntegralValue (c : ℝ) : ℝ :=
  (c - 1) * Real.log 3 - (4 / 3 : ℝ) * Real.log 2 * (c - 1 - Real.log c)

/-- The global tangent line, without presupposing its entropy majorant property. -/
def linearEnvelope (k : ℝ) : ℝ :=
  Real.log 3 - (4 / 3 : ℝ) * Real.log 2 * k

def linearPotential (T : ℝ) : ℝ := linearEnvelope (Real.exp (-T))

theorem continuous_linearPotential : Continuous linearPotential := by
  unfold linearPotential linearEnvelope
  fun_prop

theorem linearPotential_monotone : Monotone linearPotential := by
  intro x y hxy
  have he : Real.exp (-y) ≤ Real.exp (-x) :=
    Real.exp_le_exp.mpr (neg_le_neg hxy)
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hm := mul_le_mul_of_nonneg_left he
    (show 0 ≤ (4 / 3 : ℝ) * Real.log 2 by positivity)
  unfold linearPotential linearEnvelope
  linarith

theorem linearPotential_concave :
    ConcaveOn ℝ (Set.Ici (0 : ℝ)) linearPotential := by
  refine ⟨convex_Ici 0, ?_⟩
  intro x hx y hy a b ha hb hab
  have he := _root_.convexOn_exp.2 (Set.mem_univ (-x)) (Set.mem_univ (-y)) ha hb hab
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hm := mul_le_mul_of_nonneg_left he
    (show 0 ≤ (4 / 3 : ℝ) * Real.log 2 by positivity)
  simp only [smul_eq_mul] at hm
  change a * linearPotential x + b * linearPotential y ≤
    linearPotential (a * x + b * y)
  unfold linearPotential linearEnvelope
  have heq : -(a * x + b * y) = a * (-x) + b * (-y) := by ring
  rw [heq]
  calc
    _ = (a + b) * Real.log 3 - (4 / 3 : ℝ) * Real.log 2 *
        (a * Real.exp (-x) + b * Real.exp (-y)) := by ring
    _ = Real.log 3 - (4 / 3 : ℝ) * Real.log 2 *
        (a * Real.exp (-x) + b * Real.exp (-y)) := by rw [hab, one_mul]
    _ ≤ _ := sub_le_sub_left hm _

theorem linearPotential_nonneg {T : ℝ} (hT : 0 ≤ T) :
    0 ≤ linearPotential T := by
  have he : Real.exp (-T) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr hT)
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hm := mul_le_mul_of_nonneg_left he
    (show 0 ≤ (4 / 3 : ℝ) * Real.log 2 by positivity)
  unfold linearPotential linearEnvelope
  nlinarith [log_two_upper, log_three_lower]

theorem linearPotential_le_log_three (T : ℝ) :
    linearPotential T ≤ Real.log 3 := by
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  unfold linearPotential linearEnvelope
  have hm : 0 ≤ (4 / 3 : ℝ) * Real.log 2 * Real.exp (-T) := by positivity
  linarith

/-- The integral is evaluated exactly; the scalar majorant is a separate premise. -/
theorem integral_linearEnvelope {c : ℝ} (hc : 1 ≤ c) :
    (∫ t in (1 : ℝ)..c, linearEnvelope (1 - 1 / t)) = linearIntegralValue c := by
  have hi : IntervalIntegrable (fun t : ℝ => 1 / t) volume 1 c := by
    apply ContinuousOn.intervalIntegrable_of_Icc hc
    exact continuousOn_const.div continuousOn_id (fun t ht => ne_of_gt (by linarith [ht.1]))
  unfold linearEnvelope linearIntegralValue
  rw [intervalIntegral.integral_sub intervalIntegrable_const
    ((intervalIntegrable_const.sub hi).const_mul _),
    intervalIntegral.integral_const_mul,
    intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const, intervalIntegral.integral_const,
    _root_.integral_one_div_of_pos (by norm_num) (by linarith)]
  simp only [smul_eq_mul, div_one, mul_one]

/-- A rational upper margin; no floating-point evaluation is used. -/
theorem linear_integral_value_upper :
    linearIntegralValue (51 / 20 : ℝ) < (114 / 100 : ℝ) := by
  have hb : (6139 / 10000 : ℝ) ≤ 31 / 20 - Real.log (51 / 20 : ℝ) := by
    linarith [log_conductor_upper]
  have hprod := mul_le_mul log_two_lower.le hb
    (by norm_num : (0 : ℝ) ≤ 6139 / 10000) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  unfold linearIntegralValue
  nlinarith [log_three_upper]

theorem scalar_contradiction_margin :
    linearIntegralValue (51 / 20 : ℝ) < 4 * Real.log (4 / 3 : ℝ) :=
  linear_integral_value_upper.trans (by linarith [entropy_surplus_lower])

theorem log_optimized_conductor_upper :
    Real.log (101 / 40 : ℝ) < (9263 / 10000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (61 / 141 : ℝ))
    (by norm_num) (by norm_num) 10
  norm_num [Finset.sum_range_succ] at h
  linarith

theorem entropy_surplus_sharp_lower :
    (11507 / 10000 : ℝ) < 4 * Real.log (4 / 3 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1 / 7 : ℝ))
    (by norm_num) (by norm_num) 3
  norm_num [Finset.sum_range_succ] at h
  linarith

/-- The sharpened prefix parameters retain a strictly positive exponential margin. -/
theorem optimized_prefix_exponent_margin :
    (1 / 10000 : ℝ) < (101 / 40 : ℝ) * Real.log 3 -
      (4001 / 1000 : ℝ) * Real.log 2 - (1 / 2000 : ℝ) := by
  linarith [log_three_lower, log_two_upper]

theorem optimized_linear_integral_value_upper :
    linearIntegralValue (101 / 40 : ℝ) < (11223 / 10000 : ℝ) := by
  have hb : (5987 / 10000 : ℝ) ≤ 61 / 40 - Real.log (101 / 40 : ℝ) := by
    linarith [log_optimized_conductor_upper]
  have hprod := mul_le_mul log_two_lower.le hb
    (by norm_num : (0 : ℝ) ≤ 5987 / 10000) (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  unfold linearIntegralValue
  nlinarith [log_three_upper]

/-- Exact scalar margin for the proposed `41/40` decay exponent. -/
theorem optimized_scaled_integral_margin :
    (41 / 40 : ℝ) * linearIntegralValue (101 / 40 : ℝ) <
      4 * Real.log (4 / 3 : ℝ) := by
  linarith [optimized_linear_integral_value_upper, entropy_surplus_sharp_lower]

end Collatz.TiltedSyracuseLaws.Scalar
