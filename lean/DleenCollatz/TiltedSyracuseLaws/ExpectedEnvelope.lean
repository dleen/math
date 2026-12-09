import DleenCollatz.TiltedSyracuseLaws.Envelope
import Mathlib.Analysis.Convex.Integral

/-! # The entropy envelope for arbitrary random probability vectors (P12) -/
noncomputable section
open MeasureTheory Set
namespace Collatz.TiltedSyracuseLaws.ExpectedEnvelope
open Envelope

/-- Lemma `lem:envelope`(d) for an arbitrary probability space. -/
theorem expected_entropy_le_barf {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] (P : Ω → Fin 3 → ℝ)
    (hP : Measurable P) (hp : ∀ ω, IsProbability (P ω)) :
    (∫ ω, entropy (P ω) ∂μ) ≤ barf (∫ ω, collision (P ω) ∂μ) := by
  have hE0 (ω : Ω) : 0 ≤ entropy (P ω) := by
    exact Finset.sum_nonneg fun i _ =>
      Real.negMulLog_nonneg ((hp ω).1 i) (probability_coordinate_le_one (hp ω) i)
  have hE1 (ω : Ω) : entropy (P ω) ≤ Real.log 3 :=
    (entropy_le_barf (hp ω)).trans (barf_mem_entropy_range (collision_mem_unit (hp ω))).2
  have hEm : Measurable (fun ω => entropy (P ω)) := by
    unfold entropy
    exact Finset.measurable_sum _ (fun i _ =>
      Real.continuous_negMulLog.measurable.comp ((measurable_pi_apply i).comp hP))
  have hkm : Measurable (fun ω => collision (P ω)) := by
    unfold collision
    fun_prop
  have hEi : Integrable (fun ω => entropy (P ω)) μ := by
    apply (integrable_const (Real.log 3)).mono' hEm.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun ω => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (hE0 ω)] using hE1 ω)
  have hki : Integrable (fun ω => collision (P ω)) μ := by
    apply (integrable_const (1 : ℝ)).mono' hkm.aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun ω => by
      simpa only [Real.norm_eq_abs, abs_of_nonneg (collision_mem_unit (hp ω)).1] using
        (collision_mem_unit (hp ω)).2)
  have hbi : Integrable (fun ω => barf (collision (P ω))) μ := by
    apply (integrable_const (Real.log 3)).mono'
      (continuous_barf.measurable.comp hkm).aestronglyMeasurable
    exact Filter.Eventually.of_forall (fun ω => by
      simpa only [Function.comp_apply, Real.norm_eq_abs,
        abs_of_nonneg (barf_mem_entropy_range (collision_mem_unit (hp ω))).1] using
        (barf_mem_entropy_range (collision_mem_unit (hp ω))).2)
  have hj := barf_concave.le_map_integral continuous_barf.continuousOn isClosed_Icc
    (Filter.Eventually.of_forall fun ω => collision_mem_unit (hp ω)) hki hbi
  exact (integral_mono hEi hbi fun ω => entropy_le_barf (hp ω)).trans hj

end Collatz.TiltedSyracuseLaws.ExpectedEnvelope
