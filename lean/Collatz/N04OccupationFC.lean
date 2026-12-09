import Collatz.N04ActualFixedCylinder

/-!
# Actual occupation and the literal odd-offset chart

The actual occupation records the odd offset `D`, whereas clock-control
cells record `W = halfP (D - 1)`. This module keeps the original initial
signed offset in the occupation and applies that chart only afterward.
The upstream compactness/uniqueness theorem supplies convergence from every
signed offset at physical level one; no invariant or Haar law is supplied.
-/

namespace Collatz.N04OccupationFC

noncomputable section

open Set MeasureTheory Filter
open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04ClockControl
open Collatz.N04ExcursionProcess Collatz.N04EpochOccupation
open Collatz.N04LevelGridLimit Collatz.N04OccupationLimitStationarity
open Collatz.N04ActualFixedCylinder
open scoped ENNReal Topology Classical

local instance occupationFCMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance occupationFCBorelZ2 : BorelSpace Z2 := ⟨rfl⟩

/-- Exact halving is continuous, including its prescribed zero extension
off the even principal ideal. -/
theorem continuous_halfP : Continuous (halfP : Z2 → Z2) := by
  have heq : (halfP : Z2 → Z2) =
      (fun x => if parityP x then 0 else padicShortcut x) := by
    funext x
    cases hx : parityP x
    · simp only [Bool.false_eq_true, ite_false]
      simp only [padicShortcut, hx, Bool.false_eq_true, ite_false]
    · have hndvd : ¬ (2 : Z2) ∣ x := by
        intro h
        have hp := (two_dvd_iff_parityHom x).mp h
        have hp' := (parityP_true_iff x).mp hx
        rw [hp] at hp'
        exact zero_ne_one hp'
      simp [halfP, hndvd]
  rw [heq]
  exact continuous_parity_if continuous_const continuous_padicShortcut

/-- The source's literal chart: actual odd offset `D = 2W + 1`. -/
def oddHalfChart (z : RawState) : RawState := (z.1, halfP (z.2 - 1))

theorem continuous_oddHalfChart : Continuous oddHalfChart :=
  continuous_fst.prodMk (continuous_halfP.comp (continuous_snd.sub continuous_const))

theorem oddHalfChart_oddChart (J W : Z2) : oddHalfChart (J, 2 * W + 1) = (J, W) := by
  have h : 2 * W + 1 - 1 = 2 * W := by ring
  simp only [oddHalfChart, h, halfP_two_mul]

theorem oddHalfChart_eq_oddDecode_of_odd (z : RawState) (hz : parityP z.2 = true) :
    oddHalfChart z = oddDecode z := by
  have hpar : parityP (z.2 - 1) = false := by
    apply (parityP_false_iff _).mpr
    rw [map_sub, map_one, (parityP_true_iff _).mp hz, sub_self]
  simp only [oddHalfChart, oddDecode, raw0_even _ _ hpar]

/-- Push the actual expected-count occupation through the literal offset
chart; `D` remains the original signed initial offset. -/
def chartOccupation (D : ℤ) (m : ℕ) : Measure RawState :=
  Measure.map oddHalfChart (normalizedEpochOccupation ⟨1, D⟩ m)

local instance occupationFCFiniteNormalized (D : ℤ) (m : ℕ) :
    IsFiniteMeasure (normalizedEpochOccupation ⟨1, D⟩ m) :=
  normalizedOccupation_finite D m

instance chartOccupation_finite (D : ℤ) (m : ℕ) : IsFiniteMeasure (chartOccupation D m) :=
  (normalizedEpochOccupation ⟨1, D⟩ m).isFiniteMeasure_map oddHalfChart

theorem chartOccupation_eq_oddChartOccupation (D : ℤ) (m : ℕ) :
    chartOccupation D m = oddChartOccupation D m := by
  apply Measure.map_congr
  have hs : ∀ᵐ z ∂normalizedEpochOccupation ⟨1, D⟩ m, parityP z.2 = true := by
    rw [ae_iff]
    exact normalized_occupation_odd_compl_null ⟨1, D⟩ m
  filter_upwards [hs] with z hz
  exact oddHalfChart_eq_oddDecode_of_odd z hz

/-- Full actual occupation convergence on every real continuous test.
This is the expected-count normalized law, for each signed initial offset. -/
theorem actual_normalizedOccupation_weak_limit (D : ℤ) (f : RawState → ℝ)
    (hf : Continuous f) :
    Tendsto (fun m => ∫ z, f z ∂normalizedEpochOccupation ⟨1, D⟩ m) atTop
      (𝓝 (∫ z, f z ∂haar.prod (parityChartMeasure 1))) :=
  actual_occupation_continuous_limit D f hf

/-- Each fixed joint cylinder of the literal odd-offset chart has the
product-Haar limit. The physical startup offset is never replaced by `2D+1`. -/
theorem actual_chartCellMass_limit (D : ℤ) (q : ℕ) (u w : ZMod (2 ^ q)) :
    Tendsto (fun m => chartCellMass (chartOccupation D m) q u w) atTop
      (𝓝 (((2 : ℝ) ^ q)⁻¹ ^ 2)) := by
  simpa only [chartOccupation_eq_oddChartOccupation] using
    actual_odd_chart_cell_limit D q u w

/-- Actual FC in the exact chart consumed by clock control, at every fixed
precision and every signed original offset at physical level one. -/
theorem actual_fixedCylinderError_limit (D : ℤ) (q : ℕ) :
    Tendsto (fun m => fixedCylinderError (chartCellMass (chartOccupation D m) q))
      atTop (𝓝 0) := by
  simpa only [chartOccupation_eq_oddChartOccupation] using
    N04ActualFixedCylinder.actual_fixedCylinderError_limit D q

end
end Collatz.N04OccupationFC
