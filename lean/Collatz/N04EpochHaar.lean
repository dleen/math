import Collatz.N04EpochRigidity

/-!
# Exact mean four for the literal stationary epoch return

Product Haar gives mass one quarter to the odd-level, odd-offset section.
The proved occupation section identity then fixes the finite return mean.
-/

namespace Collatz.N04EpochOccupation

noncomputable section

open Set MeasureTheory Collatz.ShortcutPair Collatz.N04RawCompact
open scoped ENNReal

local instance : MeasurableSpace Z2 := borel Z2
local instance : BorelSpace Z2 := ⟨rfl⟩

theorem haar_odd_mass : haar {x : Z2 | parityP x = true} = (2 : ℝ≥0∞)⁻¹ := by
  let O : Set Z2 := {x | parityP x = true}
  have hO : MeasurableSet O := (clopen_parityP true).isClosed.measurableSet
  have hm (a : Z2) : Measurable (fun x : Z2 => 2 * x + a) := by fun_prop
  have h₀ : parityChartMeasure 0 O = 0 := by
    rw [parityChartMeasure, Measure.map_apply (hm 0) hO]
    have heq : (fun x : Z2 => 2 * x + 0) ⁻¹' O = ∅ := by
      ext x
      simp [O, parityP_two_mul]
    rw [heq, measure_empty]
  have h₁ : parityChartMeasure 1 O = 1 := by
    rw [parityChartMeasure, Measure.map_apply (hm 1) hO]
    have heq : (fun x : Z2 => 2 * x + 1) ⁻¹' O = univ := by
      ext x
      simp [O, parityP_two_mul_add_one]
    rw [heq, measure_univ]
  have h := congrArg (fun ν : Measure Z2 => ν O) parityHaarMixture_eq_haar
  simpa only [parityHaarMixture, add_apply, smul_apply, smul_eq_mul,
    h₀, h₁, mul_zero, mul_one, zero_add] using h.symm

theorem rawHaar_epochSection : rawHaar epochSection = (4 : ℝ≥0∞)⁻¹ := by
  have heq : epochSection =
      {s : Z2 | parityP s = true} ×ˢ {D : Z2 | parityP D = true} := by
    ext z
    rfl
  rw [heq, rawHaar, Measure.prod_prod, haar_odd_mass]
  have h := ENNReal.mul_inv
    (a := (2 : ℝ≥0∞)) (b := (2 : ℝ≥0∞))
    (Or.inl (by norm_num)) (Or.inl (by norm_num))
  simpa only [show (2 : ℝ≥0∞) * 2 = 4 by norm_num] using h.symm

/-- Finite mean and invariance for the actual first-return law force mean four. -/
theorem occupationMass_eq_four (η : Measure RawState) [IsProbabilityMeasure η]
    (hsection : η.restrict epochSection = η) (hlevel : η.fst ≪ haar)
    (hfinite : occupationMass η < ∞) (hreturn : returnLaw η = η) :
    occupationMass η = 4 := by
  have h := rawHaar_restrict_section_eq η hsection hlevel hfinite hreturn
  have hu := congrArg (fun ν : Measure RawState => ν univ) h
  rw [Measure.restrict_apply_univ, rawHaar_epochSection, smul_apply,
    smul_eq_mul, measure_univ, mul_one] at hu
  have hi := congrArg (fun r : ℝ≥0∞ => r⁻¹) hu
  simpa using hi.symm

/-- The original invariant epoch law is exactly normalized Haar on the section. -/
theorem invariantReturnLaw_eq_sectionHaar (η : Measure RawState) [IsProbabilityMeasure η]
    (hsection : η.restrict epochSection = η) (hlevel : η.fst ≪ haar)
    (hfinite : occupationMass η < ∞) (hreturn : returnLaw η = η) :
    η = (4 : ℝ≥0∞) • rawHaar.restrict epochSection := by
  have h := rawHaar_restrict_section_eq η hsection hlevel hfinite hreturn
  rw [occupationMass_eq_four η hsection hlevel hfinite hreturn] at h
  have hi := congrArg (fun ν : Measure RawState => (4 : ℝ≥0∞) • ν) h
  rw [smul_smul, ENNReal.mul_inv_cancel
    (by norm_num : (4 : ℝ≥0∞) ≠ 0) (by norm_num : (4 : ℝ≥0∞) ≠ ∞), one_smul] at hi
  exact hi.symm

end
end Collatz.N04EpochOccupation
