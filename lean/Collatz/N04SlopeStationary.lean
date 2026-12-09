import Collatz.N04SlopeBalls
import Mathlib

/-!
# No stationary probability for the literal N04 signed slope driver

Stationarity is the equal-weight sum of the two actual pushforwards on the
two-adic field. The unit-ball preimages partition that ball, so its finite
stationary mass is halved and hence zero. Each outer dyadic ball has the
same mass as its predecessor, and the balls exhaust the field.
-/

namespace Collatz.N04SlopeBalls

noncomputable section

open Set MeasureTheory
open scoped ENNReal

local instance : MeasurableSpace (Padic 2) := borel (Padic 2)
local instance : BorelSpace (Padic 2) := ⟨rfl⟩

def dyadicBall (k : ℕ) : Set (Padic 2) := {B | ‖B‖ ≤ (2 : ℝ) ^ k}

theorem measurableSet_dyadicBall (k : ℕ) : MeasurableSet (dyadicBall k) :=
  measurableSet_le continuous_norm.measurable measurable_const

theorem continuous_slopeStep (b : Bool) : Continuous (fun B : Padic 2 => slopeStep B b) := by
  unfold slopeStep Collatz.N04WordSignature.affineMinusStep
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    fun_prop
  · simp only [ite_true]
    fun_prop

def SlopeStationary (μ : Measure (Padic 2)) : Prop :=
  μ = (2 : ℝ≥0∞)⁻¹ • Measure.map (fun B => slopeStep B false) μ +
    (2 : ℝ≥0∞)⁻¹ • Measure.map (fun B => slopeStep B true) μ

theorem slope_preimage_ball_succ (k : ℕ) (b : Bool) :
    (fun B : Padic 2 => slopeStep B b) ⁻¹' dyadicBall (k + 1) = dyadicBall k := by
  ext B
  exact slopeStep_ball_succ_iff k B b

theorem unit_preimages_disjoint :
    Disjoint ((fun B : Padic 2 => slopeStep B false) ⁻¹' dyadicBall 0)
      ((fun B : Padic 2 => slopeStep B true) ⁻¹' dyadicBall 0) := by
  apply Set.disjoint_left.mpr
  intro B h0 h1
  change ‖slopeStep B false‖ ≤ 1 at h0
  change ‖slopeStep B true‖ ≤ 1 at h1
  have h := avg_unit_ball B
  simp only [Collatz.ShortcutPair.Binary.avg, ballIndicator, pow_zero, h0, h1, ite_true] at h
  split_ifs at h <;> norm_num at h

theorem unit_preimages_union :
    ((fun B : Padic 2 => slopeStep B false) ⁻¹' dyadicBall 0) ∪
      ((fun B : Padic 2 => slopeStep B true) ⁻¹' dyadicBall 0) = dyadicBall 0 := by
  ext B
  change (‖slopeStep B false‖ ≤ 1 ∨ ‖slopeStep B true‖ ≤ 1) ↔ ‖B‖ ≤ 1
  have h := avg_unit_ball B
  unfold Collatz.ShortcutPair.Binary.avg ballIndicator at h
  simp only [pow_zero] at h
  by_cases h0 : ‖slopeStep B false‖ ≤ 1 <;>
    by_cases h1 : ‖slopeStep B true‖ ≤ 1 <;>
    by_cases hB : ‖B‖ ≤ 1 <;>
    simp only [h0, h1, hB, ite_true, ite_false] at h ⊢ <;> norm_num at *

theorem stationary_ball_identity (μ : Measure (Padic 2)) (hμ : SlopeStationary μ) (k : ℕ) :
    μ (dyadicBall k) =
      (2 : ℝ≥0∞)⁻¹ * μ ((fun B => slopeStep B false) ⁻¹' dyadicBall k) +
        (2 : ℝ≥0∞)⁻¹ * μ ((fun B => slopeStep B true) ⁻¹' dyadicBall k) := by
  have h := congrArg (fun ν : Measure (Padic 2) => ν (dyadicBall k)) hμ
  simpa only [add_apply, smul_apply, smul_eq_mul,
    Measure.map_apply (continuous_slopeStep false).measurable (measurableSet_dyadicBall k),
    Measure.map_apply (continuous_slopeStep true).measurable (measurableSet_dyadicBall k)] using h

theorem stationary_unit_ball_zero (μ : Measure (Padic 2)) [IsProbabilityMeasure μ]
    (hμ : SlopeStationary μ) : μ (dyadicBall 0) = 0 := by
  have hsum :
      μ ((fun B => slopeStep B false) ⁻¹' dyadicBall 0) +
        μ ((fun B => slopeStep B true) ⁻¹' dyadicBall 0) = μ (dyadicBall 0) := by
    rw [← measure_union unit_preimages_disjoint
      ((measurableSet_dyadicBall 0).preimage (continuous_slopeStep true).measurable),
      unit_preimages_union]
  have hhalf : μ (dyadicBall 0) = (2 : ℝ≥0∞)⁻¹ * μ (dyadicBall 0) := by
    calc
      μ (dyadicBall 0) =
          (2 : ℝ≥0∞)⁻¹ * μ ((fun B => slopeStep B false) ⁻¹' dyadicBall 0) +
            (2 : ℝ≥0∞)⁻¹ * μ ((fun B => slopeStep B true) ⁻¹' dyadicBall 0) :=
        stationary_ball_identity μ hμ 0
      _ = (2 : ℝ≥0∞)⁻¹ * μ (dyadicBall 0) := by rw [← mul_add, hsum]
  have hr := congrArg ENNReal.toReal hhalf
  norm_num only [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofNat] at hr
  have hz : (μ (dyadicBall 0)).toReal = 0 := by linarith
  rcases (ENNReal.toReal_eq_zero_iff _).mp hz with h | h
  · exact h
  · exact (measure_ne_top μ (dyadicBall 0) h).elim

theorem stationary_all_balls_zero (μ : Measure (Padic 2)) [IsProbabilityMeasure μ]
    (hμ : SlopeStationary μ) (k : ℕ) : μ (dyadicBall k) = 0 := by
  induction k with
  | zero => exact stationary_unit_ball_zero μ hμ
  | succ k ih =>
      rw [stationary_ball_identity μ hμ (k + 1), slope_preimage_ball_succ,
        slope_preimage_ball_succ, ih]
      simp

theorem dyadicBalls_cover : (⋃ k : ℕ, dyadicBall k) = Set.univ := by
  ext B
  simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
  let k : ℕ := ⌈‖B‖⌉₊
  have hp : ∀ n : ℕ, n ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
        have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        rw [pow_succ]
        omega
  refine ⟨k, ?_⟩
  change ‖B‖ ≤ (2 : ℝ) ^ k
  have hceil : ‖B‖ ≤ (k : ℝ) := Nat.le_ceil _
  exact hceil.trans (by exact_mod_cast hp k)

/-- The coefficient driver in the literal curve transport admits no stationary probability. -/
theorem no_stationary_slope_probability (μ : Measure (Padic 2)) [IsProbabilityMeasure μ] :
    ¬SlopeStationary μ := by
  intro hμ
  have hm : μ Set.univ ≤ 0 := by
    rw [← dyadicBalls_cover]
    calc
      μ (⋃ k : ℕ, dyadicBall k) ≤ ∑' k : ℕ, μ (dyadicBall k) := measure_iUnion_le _
      _ = 0 := by simp [stationary_all_balls_zero μ hμ]
  have h : (1 : ℝ≥0∞) ≤ 0 := by simpa only [measure_univ] using hm
  exact (not_le_of_gt (by norm_num : (0 : ℝ≥0∞) < 1)) h

end
end Collatz.N04SlopeBalls
