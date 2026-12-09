import Collatz.N04ActualTruncatedTypicality
import Collatz.N04OccupationConvergence
import Mathlib.Probability.Kernel.Composition.IntegralCompProd
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Full literal epoch observers for actual occupation

The full observer uses powers of the literal positive-return kernel. Finite
approximations cap each of the finitely many return intervals separately;
these increase to the same full observer. All caps and lags are fixed before
taking the actual expected-count occupation limit.
-/

namespace Collatz.N04ActualTypicality

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter Function
open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04ClockTypicality
open Collatz.N04ClockControl Collatz.N04EpochOccupation
open Collatz.N04FiniteReturnContinuity Collatz.N04KilledEpochOccupation
open Collatz.N04OccupationConvergence Collatz.N04OccupationFC
open Collatz.N04ActualFixedCylinder
open scoped ENNReal BigOperators Topology Classical ProbabilityTheory

local instance typicalityMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance typicalityBorelZ2 : BorelSpace Z2 := ⟨rfl⟩

local instance literalReturn_finite : IsFiniteKernel literalReturnKernel :=
  ⟨1, by finiteness, literalReturnKernel_mass_le_one⟩

local instance finiteReturn_finite (H : ℕ) : IsFiniteKernel (finiteReturnKernel H) :=
  ⟨1, by finiteness, fun z => finiteReturnKernel_mass_le_one z H⟩

/-- The complete `ell`-th positive epoch observer, with literal exceptional
fibres and zero payment on nonarrival. -/
def fullEpochReward (f : RawState → ℝ) (ell : ℕ) (z : RawState) : ℝ :=
  ∫ y, f y ∂(literalReturnKernel ^ ell) z

/-- The full capped holding Cesaro bias, before the odd chart pullback. -/
def fullCesaroBias (k L : ℕ) (z : RawState) : ℝ :=
  (∑ i ∈ Finset.range (L + 1), fullEpochReward (cappedBias k) (L + i) z) /
    (L + 1 : ℕ)

/-- Literal source coordinates `s=2J+1`, `D=2W+1`. -/
def chartFullBias (k L : ℕ) (z : RawState) : ℝ :=
  fullCesaroBias k L (epochEmbed (oddChart z))

/-- Each interval is capped, with a common cap `H` fixed for all lags. -/
def intervalCappedReward (f : RawState → ℝ) (H : ℕ) : ℕ → RawState → ℝ
  | 0 => f
  | ell + 1 => finiteReturnReward (intervalCappedReward f H ell) H

theorem comp_mono {κ κ' η η' : Kernel RawState RawState}
    (hκ : κ ≤ κ') (hη : η ≤ η') : η ∘ₖ κ ≤ η' ∘ₖ κ' := by
  intro z
  apply Measure.le_iff.mpr
  intro B hB
  rw [Kernel.comp_apply' _ _ _ hB, Kernel.comp_apply' _ _ _ hB]
  exact (lintegral_mono (fun y => hη y B)).trans (lintegral_mono' (hκ z) le_rfl)

theorem kernel_pow_mono {κ η : Kernel RawState RawState}
    (h : κ ≤ η) (ell : ℕ) : κ ^ ell ≤ η ^ ell := by
  induction ell with
  | zero => exact le_rfl
  | succ ell ih =>
    rw [pow_succ', pow_succ']
    exact comp_mono ih h

theorem kernel_pow_mass_le_one (κ : Kernel RawState RawState)
    (hκ : ∀ z, κ z univ ≤ 1) (ell : ℕ) (z : RawState) :
    (κ ^ ell) z univ ≤ 1 := by
  induction ell generalizing z with
  | zero => change (Measure.dirac z) univ ≤ 1; simp
  | succ ell ih =>
    rw [show ell + 1 = 1 + ell by omega, Kernel.pow_add κ 1 ell, pow_one,
      Kernel.comp_apply' _ _ _ MeasurableSet.univ]
    calc
      _ ≤ ∫⁻ _y, (1 : ℝ≥0∞) ∂(κ ^ ell) z := lintegral_mono hκ
      _ ≤ 1 := by simpa using ih z

theorem finiteReturnKernel_mono : Monotone finiteReturnKernel := by
  apply monotone_nat_of_le_succ
  intro H z B
  rw [finiteReturnKernel_eq_sum, finiteReturnKernel_eq_sum, Finset.sum_range_succ,
    add_apply, add_apply]
  exact le_self_add

theorem finiteReturnKernel_le_literal (H : ℕ) :
    finiteReturnKernel H ≤ literalReturnKernel := by
  intro z
  apply Measure.le_iff.mpr
  intro B hB
  rw [finiteReturnKernel_eq_sum, literalReturnKernel, Kernel.sum_apply' _ _ hB]
  simpa only [sum_apply, sum_apply] using
    sum_le_tsum (Finset.range H)

theorem lintegral_literal_eq_iSup (g : RawState → ℝ≥0∞) (z : RawState) :
    (∫⁻ y, g y ∂literalReturnKernel z) =
      ⨆ H : ℕ, ∫⁻ y, g y ∂finiteReturnKernel H z := by
  rw [literalReturnKernel, Kernel.sum_apply, lintegral_sum_measure,
    ENNReal.tsum_eq_iSup_nat]
  congr 1
  funext H
  rw [finiteReturnKernel_eq_sum, sum_apply, lintegral_finsetSum_measure]

theorem literal_pow_eq_iSup_finite_pow (ell : ℕ) (z : RawState)
    (B : Set RawState) (hB : MeasurableSet B) :
    (literalReturnKernel ^ ell) z B = ⨆ H : ℕ, ((finiteReturnKernel H) ^ ell) z B := by
  induction ell generalizing z with
  | zero => simp
  | succ ell ih =>
    rw [Kernel.pow_add _ ell 1, pow_one, Kernel.comp_apply' _ _ _ hB]
    simp_rw [ih]
    rw [lintegral_iSup (fun H => (Kernel.measurable_coe _ hB))
      (fun H K hHK y => kernel_pow_mono (finiteReturnKernel_mono hHK) ell y B)]
    simp_rw [lintegral_literal_eq_iSup]
    apply le_antisymm
    · apply iSup_le
      intro H
      apply iSup_le
      intro K
      apply le_iSup_of_le (max H K)
      rw [Kernel.pow_add _ ell 1, pow_one, Kernel.comp_apply' _ _ _ hB]
      exact (lintegral_mono (fun y => kernel_pow_mono
        (finiteReturnKernel_mono (le_max_left H K)) ell y B)).trans
          (lintegral_mono' (finiteReturnKernel_mono (le_max_right H K) z) le_rfl)
    · apply iSup_le
      intro H
      rw [Kernel.pow_add _ ell 1, pow_one, Kernel.comp_apply' _ _ _ hB]
      exact le_iSup_of_le H (le_iSup_of_le H le_rfl)

/-- The per-interval truncations recover every complete literal epoch law.
This is a monotone first-return-series identity, not a pointwise clock rate. -/
theorem finite_return_power_mass_limit (ell : ℕ) (z : RawState) :
    Tendsto (fun H => ((finiteReturnKernel H) ^ ell) z univ) atTop
      (𝓝 ((literalReturnKernel ^ ell) z univ)) := by
  rw [literal_pow_eq_iSup_finite_pow ell z univ MeasurableSet.univ]
  have hm : Monotone (fun H => ((finiteReturnKernel H) ^ ell) z univ) :=
    fun H K hHK => kernel_pow_mono (finiteReturnKernel_mono hHK) ell z univ
  exact tendsto_atTop_iSup hm

end
end Collatz.N04ActualTypicality
