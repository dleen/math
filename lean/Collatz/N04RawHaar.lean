import Collatz.N04HaarSplit

/-!
# Haar preservation by the literal N04 raw branches

The input measure is split into its exact normalized parity charts. Each
branch composed with either input chart is one of the already proved
Haar-preserving unit-affine maps. This proves preservation by each literal
raw branch; no offset independence premise is assumed here.
-/

namespace Collatz.N04RawCompact

noncomputable section

open Set MeasureTheory Function
open Collatz.ShortcutPair
open scoped ENNReal

local instance : MeasurableSpace Z2 := borel Z2
local instance : BorelSpace Z2 := ⟨rfl⟩

def rawParityChart (a : Z2) (z : RawState) : RawState :=
  (z.1, 2 * z.2 + a)

theorem continuous_rawParityChart (a : Z2) : Continuous (rawParityChart a) := by
  unfold rawParityChart
  fun_prop

theorem map_rawParityChart (a : Z2) :
    Measure.map (rawParityChart a) rawHaar = haar.prod (parityChartMeasure a) := by
  have hm : Measurable (fun d : Z2 => 2 * d + a) := by fun_prop
  have h := Measure.map_prod_map haar haar measurable_id hm
  rw [Measure.map_id] at h
  have heq : Prod.map (id : Z2 → Z2) (fun d : Z2 => 2 * d + a) =
      rawParityChart a := by
    funext z
    rfl
  rw [heq] at h
  change haar.prod (parityChartMeasure a) = Measure.map (rawParityChart a) rawHaar at h
  exact h.symm

/-- The exact product-Haar input decomposition into the two offset parity halves. -/
theorem rawHaar_parity_split :
    rawHaar = (2 : ℝ≥0∞)⁻¹ • Measure.map (rawParityChart 0) rawHaar +
      (2 : ℝ≥0∞)⁻¹ • Measure.map (rawParityChart 1) rawHaar := by
  have h := congrArg (fun μ : Measure Z2 => haar.prod μ) parityHaarMixture_eq_haar
  rw [parityHaarMixture, Measure.prod_add, Measure.prod_smul_right,
    Measure.prod_smul_right, ← map_rawParityChart, ← map_rawParityChart] at h
  exact h.symm

theorem raw0_comp_even_chart : raw0 ∘ rawParityChart 0 = id := by
  funext z
  simp only [Function.comp_apply, rawParityChart, add_zero, raw0_even_chart]
  rfl

theorem raw0_comp_odd_chart : raw0 ∘ rawParityChart 1 =
    (fun z : RawState => (z.1 + 1, 3 * z.2 + 2)) := by
  funext z
  exact raw0_odd_chart z.1 z.2

theorem raw1_comp_even_chart : raw1 ∘ rawParityChart 0 =
    (fun z : RawState => (z.1, 3 * z.2 + shear z.1)) := by
  funext z
  simpa only [Function.comp_apply, rawParityChart, add_zero]
    using raw1_even_chart z.1 z.2

theorem raw1_comp_odd_chart : raw1 ∘ rawParityChart 1 =
    (fun z : RawState => (z.1 - 1, z.2 + shear (z.1 - 1))) := by
  funext z
  exact raw1_odd_chart z.1 z.2

/-- Each of the two literal branches separately preserves the same product Haar. -/
theorem map_raw0_rawHaar : Measure.map raw0 rawHaar = rawHaar := by
  calc
    Measure.map raw0 rawHaar = Measure.map raw0
        ((2 : ℝ≥0∞)⁻¹ • Measure.map (rawParityChart 0) rawHaar +
          (2 : ℝ≥0∞)⁻¹ • Measure.map (rawParityChart 1) rawHaar) :=
      congrArg (Measure.map raw0) rawHaar_parity_split
    _ = (2 : ℝ≥0∞)⁻¹ • rawHaar + (2 : ℝ≥0∞)⁻¹ • rawHaar := by
      rw [Measure.map_add _ _ continuous_raw0.measurable,
        Measure.map_smul, Measure.map_smul,
        Measure.map_map continuous_raw0.measurable (continuous_rawParityChart 0).measurable,
        Measure.map_map continuous_raw0.measurable (continuous_rawParityChart 1).measurable,
        raw0_comp_even_chart, raw0_comp_odd_chart, Measure.map_id,
        measurePreserving_chart_zero_odd.map_eq]
      all_goals exact continuous_raw0.measurable.aemeasurable
    _ = rawHaar := by rw [← add_smul, ENNReal.inv_two_add_inv_two, one_smul]

theorem map_raw1_rawHaar : Measure.map raw1 rawHaar = rawHaar := by
  calc
    Measure.map raw1 rawHaar = Measure.map raw1
        ((2 : ℝ≥0∞)⁻¹ • Measure.map (rawParityChart 0) rawHaar +
          (2 : ℝ≥0∞)⁻¹ • Measure.map (rawParityChart 1) rawHaar) :=
      congrArg (Measure.map raw1) rawHaar_parity_split
    _ = (2 : ℝ≥0∞)⁻¹ • rawHaar + (2 : ℝ≥0∞)⁻¹ • rawHaar := by
      rw [Measure.map_add _ _ continuous_raw1.measurable,
        Measure.map_smul, Measure.map_smul,
        Measure.map_map continuous_raw1.measurable (continuous_rawParityChart 0).measurable,
        Measure.map_map continuous_raw1.measurable (continuous_rawParityChart 1).measurable,
        raw1_comp_even_chart, raw1_comp_odd_chart,
        measurePreserving_chart_one_even.map_eq, measurePreserving_chart_one_odd.map_eq]
      all_goals exact continuous_raw1.measurable.aemeasurable
    _ = rawHaar := by rw [← add_smul, ENNReal.inv_two_add_inv_two, one_smul]

theorem measurePreserving_raw0 : MeasurePreserving raw0 rawHaar rawHaar :=
  ⟨continuous_raw0.measurable, map_raw0_rawHaar⟩

theorem measurePreserving_raw1 : MeasurePreserving raw1 rawHaar rawHaar :=
  ⟨continuous_raw1.measurable, map_raw1_rawHaar⟩

end
end Collatz.N04RawCompact
