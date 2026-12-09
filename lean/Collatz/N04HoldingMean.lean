import Collatz.N04HoldingContinuityTransfer
import Collatz.N04EpochBudget

/-!
# The literal increasing-horizon horizontal holding mean

This supremum uses the actual fair raw recursion, including level zero.
Its horizontal drift pays one step without a finite-mean assumption.
The separate Haar-level envelope must pay its initial integrated budget.
-/

namespace Collatz.N04HoldingMean

noncomputable section

open Set MeasureTheory Collatz.ShortcutPair Collatz.N04RawCompact
open Collatz.N04OddHolding Collatz.N04HoldingContinuityTransfer
open Collatz.N04EpochOccupation
open scoped ENNReal

local instance meanMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance meanBorelZ2 : BorelSpace Z2 := ⟨rfl⟩

def holdingMean (z : RawState) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (holdingCost n z)

theorem measurable_holdingMean : Measurable holdingMean :=
  Measurable.iSup (fun n => (continuous_holdingCost n).measurable.ennreal_ofReal)

theorem holdingMean_of_odd (z : RawState) (hz : parityP z.2 = true) :
    holdingMean z = 0 := by
  simp only [holdingMean, holdingCost_of_odd _ z hz, ENNReal.ofReal_zero, iSup_const]

theorem holdingMean_odd_level_le_two (z : RawState) (hz : parityP z.1 = true) :
    holdingMean z ≤ 2 := by
  apply iSup_le
  intro n
  have h := ENNReal.ofReal_le_ofReal (holdingCost_odd_level_le_two n z.1 z.2 hz)
  simpa only [ENNReal.ofReal_ofNat] using h

theorem holdingMean_compact_guard_le (r : ℕ) (s D : Z2)
    (hs : ¬(2 : Z2) ^ r ∣ s) : holdingMean (s, D) ≤ (r : ℝ≥0∞) + 2 := by
  apply iSup_le
  intro n
  have h := ENNReal.ofReal_le_ofReal (holdingCost_compact_guard_le n r s D hs)
  rw [ENNReal.ofReal_add (p := (r : ℝ)) (q := 2) (Nat.cast_nonneg r) (by norm_num)] at h
  simpa only [ENNReal.ofReal_natCast, ENNReal.ofReal_ofNat] using h

theorem holdingCost_ennreal_step (n : ℕ) (z : RawState)
    (hz : parityP z.2 = false) :
    ENNReal.ofReal (holdingCost (n + 1) z) =
      1 + ((2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (holdingCost n (raw0 z)) +
        (2 : ℝ≥0∞)⁻¹ * ENNReal.ofReal (holdingCost n (raw1 z))) := by
  have h0 := holdingCost_nonneg n (raw0 z)
  have h1 := holdingCost_nonneg n (raw1 z)
  rw [holdingCost]
  simp only [hz, Bool.false_eq_true, ite_false]
  rw [ENNReal.ofReal_add (by norm_num) (by positivity),
    ENNReal.ofReal_div_of_pos (by norm_num), ENNReal.ofReal_add h0 h1]
  simp only [ENNReal.ofReal_one, ENNReal.ofReal_ofNat, div_eq_mul_inv]
  rw [add_mul]
  ac_rfl

theorem holdingMean_horizontal_unitDrift (z : RawState)
    (hz : parityP z.2 = false) :
    1 + ((2 : ℝ≥0∞)⁻¹ * holdingMean (raw0 z) +
      (2 : ℝ≥0∞)⁻¹ * holdingMean (raw1 z)) ≤ holdingMean z := by
  have hm (b : Bool) : Monotone (fun n => (2 : ℝ≥0∞)⁻¹ *
      ENNReal.ofReal (holdingCost n (rawStep b z))) := by
    intro i j hij
    apply (ENNReal.mul_le_mul_iff_right (a := (2 : ℝ≥0∞)⁻¹)
      (by norm_num) (by norm_num)).mpr
    exact ENNReal.ofReal_le_ofReal (holdingCost_mono _ hij)
  unfold holdingMean
  rw [ENNReal.mul_iSup, ENNReal.mul_iSup,
    ENNReal.iSup_add_iSup_of_monotone (by simpa [rawStep] using hm false)
      (by simpa [rawStep] using hm true), ENNReal.add_iSup]
  apply iSup_le
  intro n
  rw [← holdingCost_ennreal_step n z hz]
  exact le_iSup (fun k => ENNReal.ofReal (holdingCost k z)) (n + 1)

theorem holdingMean_epoch_unitDrift : KilledUnitDrift (epochPotential holdingMean) :=
  epochPotential_unitDrift holdingMean holdingMean_of_odd
    holdingMean_horizontal_unitDrift holdingMean_odd_level_le_two

end
end Collatz.N04HoldingMean
