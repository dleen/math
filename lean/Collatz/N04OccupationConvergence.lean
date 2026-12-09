import Collatz.N04KilledEpochOccupation

/-!
# The finite-return approximation input to occupation convergence

This module supplies the actual raw-return approximation inequality used in
the occupation weak-limit argument. The finite observable is continuous on
the entire compact space; its error is uniform on the good-level corridor.
The actual canonical killed-epoch Green law and the weak-limit stationarity
producer are still separate obligations, not hypotheses called conclusions.
-/

namespace Collatz.N04OccupationConvergence

noncomputable section

open Set MeasureTheory ProbabilityTheory
open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04EpochOccupation
open Collatz.N04FiniteReturnContinuity Collatz.N04KilledEpochOccupation
open scoped ENNReal ProbabilityTheory

local instance convergenceMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance convergenceBorelZ2 : BorelSpace Z2 := ⟨rfl⟩

theorem kernel_comp_dirac (κ : Kernel RawState RawState) (z : RawState) :
    κ ∘ₘ Measure.dirac z = κ z := Measure.dirac_bind κ.measurable z

theorem point_returnLaw_eq_literalReturnKernel (z : RawState) :
    returnLaw (Measure.dirac z) = literalReturnKernel z := by
  rw [returnLaw_eq_literalReturnKernel, kernel_comp_dirac]

theorem point_truncatedReturnLaw_eq_finiteReturnKernel (z : RawState) (H : ℕ) :
    truncatedReturnLaw (Measure.dirac z) H = finiteReturnKernel H z := by
  rw [truncatedReturnLaw_eq_comp, kernel_comp_dirac]

/-- The literal return kernel is subprobability even at exceptional fibres. -/
theorem literalReturnKernel_mass_le_one (z : RawState) :
    literalReturnKernel z univ ≤ 1 := by
  rw [← point_returnLaw_eq_literalReturnKernel]
  simpa only [measure_univ] using returnLaw_mass_le (Measure.dirac z)

theorem finiteReturnKernel_mass_le_one (z : RawState) (H : ℕ) :
    finiteReturnKernel H z univ ≤ 1 := by
  rw [← point_truncatedReturnLaw_eq_finiteReturnKernel]
  have h := truncatedReturnLaw_mass_balance (Measure.dirac z) H
  calc
    truncatedReturnLaw (Measure.dirac z) H univ ≤
        truncatedReturnLaw (Measure.dirac z) H univ + alive (Measure.dirac z) H univ :=
          le_self_add
    _ = 1 := by simpa only [measure_univ] using h

/-- Exact lower and upper approximation to the full literal return reward.
No return identity is substituted at the exceptional levels. -/
theorem literalReturnKernel_good_approximation {f : RawState → ℝ≥0∞}
    (hf : Continuous f) {M : ℝ≥0∞} (hbound : ∀ y, f y ≤ M)
    (r H : ℕ) (z : RawState) (hz : GoodRawEpoch r z) (hH : H ≠ 0) :
    finiteReturnRewardENN f H z ≤ (∫⁻ y, f y ∂literalReturnKernel z) ∧
      (∫⁻ y, f y ∂literalReturnKernel z) ≤
        finiteReturnRewardENN f H z + M * (((r : ℝ≥0∞) + 7) / (H : ℝ≥0∞)) := by
  have hsplit := returnLaw_split (Measure.dirac z) H
  rw [point_returnLaw_eq_literalReturnKernel,
    point_truncatedReturnLaw_eq_finiteReturnKernel] at hsplit
  constructor
  · rw [hsplit, lintegral_add_measure, lintegral_finiteReturnKernel hf H z]
    exact le_self_add
  · have h := returnLaw_reward_truncation_le hbound (Measure.dirac z) H
    rw [point_returnLaw_eq_literalReturnKernel,
      point_truncatedReturnLaw_eq_finiteReturnKernel,
      lintegral_finiteReturnKernel hf H z] at h
    exact h.trans (add_le_add le_rfl
      (mul_le_mul' le_rfl (point_alive_mass_le r H z hz hH)))

/-- Real continuous nonnegative observers retain their exact finite reward. -/
theorem literalReturnKernel_good_approximation_real {f : RawState → ℝ}
    (hf : Continuous f) (hnonneg : ∀ y, 0 ≤ f y) {M : ℝ}
    (hbound : ∀ y, f y ≤ M) (r H : ℕ) (z : RawState)
    (hz : GoodRawEpoch r z) (hH : H ≠ 0) :
    ENNReal.ofReal (finiteReturnReward f H z) ≤
        (∫⁻ y, ENNReal.ofReal (f y) ∂literalReturnKernel z) ∧
      (∫⁻ y, ENNReal.ofReal (f y) ∂literalReturnKernel z) ≤
        ENNReal.ofReal (finiteReturnReward f H z) +
          ENNReal.ofReal M * (((r : ℝ≥0∞) + 7) / (H : ℝ≥0∞)) := by
  have h := literalReturnKernel_good_approximation
    (f := fun y => ENNReal.ofReal (f y)) (M := ENNReal.ofReal M)
    (ENNReal.continuous_ofReal.comp hf)
    (fun y => ENNReal.ofReal_le_ofReal (hbound y)) r H z hz hH
  simpa only [← ofReal_finiteReturnReward hnonneg H z] using h

end
end Collatz.N04OccupationConvergence
