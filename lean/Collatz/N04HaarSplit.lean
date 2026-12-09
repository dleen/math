import Collatz.N04HaarCharts
import Mathlib

/-!
# Exact even/odd decomposition of two-adic Haar for N04

The average of the two normalized parity charts is Haar. Translation
invariance is proved from the literal arithmetic charts, so this statement
does not assume a conditional offset law or a finite-state Markov quotient.
-/

namespace Collatz.N04RawCompact

noncomputable section

open Set MeasureTheory Function
open Collatz.ShortcutPair
open scoped ENNReal

local instance : MeasurableSpace Z2 := borel Z2
local instance : BorelSpace Z2 := ⟨rfl⟩

def parityChartMeasure (a : Z2) : Measure Z2 :=
  Measure.map (fun x : Z2 => 2 * x + a) haar

instance parityChartMeasure_probability (a : Z2) :
    IsProbabilityMeasure (parityChartMeasure a) := by
  constructor
  have hm : Measurable (fun x : Z2 => 2 * x + a) := by fun_prop
  rw [parityChartMeasure, Measure.map_apply hm MeasurableSet.univ,
    preimage_univ, haar_univ]

theorem map_parityChartMeasure_add (a b : Z2) :
    Measure.map (fun x : Z2 => b + x) (parityChartMeasure a) =
      parityChartMeasure (b + a) := by
  unfold parityChartMeasure
  have h0 : Measurable (fun x : Z2 => b + x) := by fun_prop
  have h1 : Measurable (fun x : Z2 => 2 * x + a) := by fun_prop
  rw [Measure.map_map h0 h1]
  congr 1
  funext x
  simp only [comp_apply]
  ring

theorem parityChartMeasure_add_two (a u : Z2) :
    parityChartMeasure (a + 2 * u) = parityChartMeasure a := by
  unfold parityChartMeasure
  have h0 : Measurable (fun x : Z2 => 2 * x + a) := by fun_prop
  have h1 : Measurable (fun x : Z2 => u + x) := by fun_prop
  calc
    Measure.map (fun x : Z2 => 2 * x + (a + 2 * u)) haar =
        Measure.map (fun x : Z2 => 2 * x + a)
          (Measure.map (fun x : Z2 => u + x) haar) := by
      rw [Measure.map_map h0 h1]
      congr 1
      funext x
      simp only [comp_apply]
      ring
    _ = Measure.map (fun x : Z2 => 2 * x + a) haar := by
      rw [map_add_left_eq_self haar u]

def parityHaarMixture : Measure Z2 :=
  (2 : ℝ≥0∞)⁻¹ • parityChartMeasure 0 +
    (2 : ℝ≥0∞)⁻¹ • parityChartMeasure 1

instance parityHaarMixture_probability : IsProbabilityMeasure parityHaarMixture := by
  constructor
  simpa [parityHaarMixture, add_apply, smul_apply, smul_eq_mul]
    using ENNReal.inv_two_add_inv_two

theorem exists_two_adic_parity_chart (b : Z2) :
    (∃ u : Z2, b = 2 * u) ∨ ∃ u : Z2, b = 2 * u + 1 := by
  cases hb : parityP b
  · exact Or.inl ⟨halfP b, (two_mul_halfP (even_numerator_zero hb)).symm⟩
  · have he : (2 : Z2) ∣ b - 1 := by
      rw [two_dvd_iff_parityHom, map_sub, (parityP_true_iff b).mp hb, map_one]
      simp
    refine Or.inr ⟨halfP (b - 1), ?_⟩
    rw [two_mul_halfP he, sub_add_cancel]

instance parityHaarMixture_addInvariant : Measure.IsAddLeftInvariant parityHaarMixture := by
  constructor
  intro b
  have hm : Measurable (fun x : Z2 => b + x) :=
    (continuous_const.add continuous_id).measurable
  rw [parityHaarMixture, Measure.map_add _ _ hm,
    Measure.map_smul, Measure.map_smul,
    map_parityChartMeasure_add, map_parityChartMeasure_add]
  pick_goal 2; exact hm.aemeasurable
  pick_goal 2; exact hm.aemeasurable
  rcases exists_two_adic_parity_chart b with ⟨u, rfl⟩ | ⟨u, rfl⟩
  · have h0 : parityChartMeasure (2 * u + 0) = parityChartMeasure 0 := by
      simpa [add_comm] using parityChartMeasure_add_two 0 u
    have h1 : parityChartMeasure (2 * u + 1) = parityChartMeasure 1 := by
      simpa [add_comm] using parityChartMeasure_add_two 1 u
    rw [h0, h1]
  · have h0 : parityChartMeasure (2 * u + 1 + 0) = parityChartMeasure 1 := by
      simpa [add_comm] using parityChartMeasure_add_two 1 u
    have h1 : parityChartMeasure (2 * u + 1 + 1) = parityChartMeasure 0 := by
      have heq : 2 * u + 1 + 1 = (0 : Z2) + 2 * (u + 1) := by ring
      rw [heq, parityChartMeasure_add_two]
    rw [h0, h1]
    exact add_comm _ _

/-- The normalized parity chart mixture is the original two-adic Haar measure. -/
theorem parityHaarMixture_eq_haar : parityHaarMixture = haar := by
  let c : NNReal := Measure.addHaarScalarFactor parityHaarMixture haar
  have h : parityHaarMixture = c • haar :=
    Measure.isAddInvariant_eq_smul_of_compactSpace parityHaarMixture haar
  have hc : (c : ℝ≥0∞) = 1 := by
    have hu := congrArg (fun μ : Measure Z2 => μ univ) h
    simpa [smul_apply, smul_eq_mul] using hu.symm
  have hc' : c = 1 := ENNReal.coe_eq_one.mp hc
  simpa [hc'] using h

end
end Collatz.N04RawCompact
