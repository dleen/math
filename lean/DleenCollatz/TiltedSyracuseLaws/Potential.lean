import DleenCollatz.TiltedSyracuseLaws.ScaleCriterion
import DleenCollatz.TiltedSyracuseLaws.Interval

/-!
# P12 scalar criterion interfaces

The literal `Phi` integral is bounded by the closed tangent integral and is
equal to it at exponent one for conductors at most `4/3`. These statements
connect the independent interval certificate to the actual scalar criterion.
The quarter-law certificate here is the smaller exponent `41/40` in P12;
the manuscript's stronger `27/25` certificate is not included.
-/
noncomputable section
open MeasureTheory Set
namespace Collatz.TiltedSyracuseLaws.Potential
open Envelope Scalar ScaleCriterion

private theorem ratio_mem_unit {t : ℝ} (ht : 1 ≤ t) :
    (t - 1) / t ∈ Icc (0 : ℝ) 1 := by
  have ht0 : 0 < t := by linarith
  constructor
  · exact div_nonneg (by linarith) ht0.le
  · apply (div_le_iff₀ ht0).mpr
    linarith

private theorem ratio_continuousOn {c : ℝ} :
    ContinuousOn (fun t : ℝ => (t - 1) / t) (Icc 1 c) :=
  (continuousOn_id.sub continuousOn_const).div continuousOn_id (fun t ht => by linarith [ht.1])

/-- The integral of the true envelope is at most the displayed tangent integral. -/
theorem Phi_one_le_linearIntegralValue {c : ℝ} (hc : 1 ≤ c) :
    Phi c 1 ≤ linearIntegralValue c := by
  rw [Phi, ← integral_linearEnvelope hc]
  simp only [Real.rpow_one]
  have hf : IntervalIntegrable (fun t : ℝ => barf ((t - 1) / t)) volume 1 c :=
    (continuous_barf.comp_continuousOn ratio_continuousOn).intervalIntegrable_of_Icc hc
  have hg : IntervalIntegrable (fun t : ℝ => linearEnvelope (1 - 1 / t)) volume 1 c := by
    apply ContinuousOn.intervalIntegrable_of_Icc hc
    unfold linearEnvelope
    fun_prop (disch := intro t ht; linarith [ht.1])
  apply intervalIntegral.integral_mono_on hc hf hg
  intro t ht
  have he : (t - 1) / t = 1 - 1 / t := by field_simp [show t ≠ 0 by linarith [ht.1]]
  simpa only [he, line, envelopeSlope, linearEnvelope] using barf_le_line (ratio_mem_unit ht.1)

/-- Equation (closed) in P12, including the endpoint `c=4/3`. -/
theorem Phi_one_eq_linearIntegralValue {c : ℝ} (hc0 : 1 ≤ c) (hc1 : c ≤ 4 / 3) :
    Phi c 1 = linearIntegralValue c := by
  rw [Phi, ← integral_linearEnvelope hc0]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le hc0] at ht
  have ht0 : 0 < t := by linarith [ht.1]
  have hk : (t - 1) / t ≤ 1 / 4 := by
    apply (div_le_iff₀ ht0).mpr
    linarith [ht.2]
  have he : (t - 1) / t = 1 - 1 / t := by field_simp [show t ≠ 0 by linarith [ht.1]]
  change barf (((t - 1) / t) ^ (1 : ℝ)) = linearEnvelope (1 - 1 / t)
  rw [Real.rpow_one, barf_low hk, he]
  rfl

/-- Lemma `lem:envelope`(c), the dilation bound for the full integral. -/
theorem Phi_dilation_le {c κ : ℝ} (hc : 1 ≤ c) (hκ : 1 ≤ κ) :
    Phi c κ ≤ κ * Phi c 1 := by
  have h := ScaleDecay.scaleIntegral_dilation_le hc hκ continuous_g.continuousOn
    g_concave g_zero (fun T hT => by
      rw [abs_of_nonneg (g_mem_entropy_range hT).1]
      exact (g_mem_entropy_range hT).2)
  rwa [scaleIntegral_eq_Phi hc, scaleIntegral_eq_Phi hc] at h

/-- The exponent-one integral is nonnegative. -/
theorem Phi_one_nonneg {c : ℝ} (hc : 1 ≤ c) : 0 ≤ Phi c 1 := by
  apply intervalIntegral.integral_nonneg hc
  intro t ht
  simp only [Real.rpow_one]
  exact (barf_mem_entropy_range (ratio_mem_unit ht.1)).1

/-- The strict exponent-one gap yields an exponent above one by the dilation
bound alone. This proves the last assertion of `thm:criterion` without an
additional continuity argument. -/
theorem exists_exponent_gt_one {c Δ : ℝ} (hc : 1 ≤ c) (h : Phi c 1 < Δ) :
    ∃ κ : ℝ, 1 < κ ∧ Phi c κ < Δ := by
  have h0 := Phi_one_nonneg hc
  let ε := (Δ - Phi c 1) / (Phi c 1 + 1)
  have hd : 0 < Phi c 1 + 1 := by linarith
  have hε : 0 < ε := div_pos (sub_pos.mpr h) hd
  have he : ε * (Phi c 1 + 1) = Δ - Phi c 1 := div_mul_cancel₀ _ hd.ne'
  refine ⟨1 + ε / 2, by linarith, ?_⟩
  apply (Phi_dilation_le hc (by linarith : 1 ≤ 1 + ε / 2)).trans_lt
  nlinarith

/-- A shorter exact quarter scalar certificate, at the secondary exponent
`41/40` explicitly recorded in P12. No density or information rate is assumed. -/
theorem quarter_scalar_41_40 :
    4 * Real.log 2 / Real.log 3 < (101 / 40 : ℝ) ∧
    Phi (101 / 40 : ℝ) (41 / 40 : ℝ) < 4 * Real.log (4 / 3 : ℝ) := by
  constructor
  · apply (div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 3))).mpr
    linarith [optimized_prefix_exponent_margin, Real.log_pos (by norm_num : (1 : ℝ) < 2)]
  · exact (Phi_dilation_le (by norm_num) (by norm_num)).trans_lt
      ((mul_le_mul_of_nonneg_left (Phi_one_le_linearIntegralValue (by norm_num))
        (by norm_num : (0 : ℝ) ≤ 41 / 40)).trans_lt optimized_scaled_integral_margin)

/-- The exact full-envelope scalar criterion throughout P12's tilt interval. -/
theorem interval_scalar_Phi {θ : ℝ}
    (hθ : θ ∈ Icc (1 / 2 : ℝ) Interval.endpoint) :
    ∃ c : ℝ, max 1 (Real.log 2 / (θ * Real.log 3)) < c ∧ c ≤ 4 / 3 ∧
      Phi c 1 < Interval.entropySurplus θ := by
  obtain ⟨c, hc, hc4, hc1, hm⟩ := Interval.scalar_interval hθ
  exact ⟨c, max_lt hc1 hc, hc4, (Phi_one_eq_linearIntegralValue hc1.le hc4).trans_lt hm⟩
/-- The scalar interval certificate with a genuinely summable exponent. -/
theorem interval_scalar_summable_exponent {θ : ℝ}
    (hθ : θ ∈ Icc (1 / 2 : ℝ) Interval.endpoint) :
    ∃ c κ : ℝ, max 1 (Real.log 2 / (θ * Real.log 3)) < c ∧ c ≤ 4 / 3 ∧
      1 < κ ∧ Phi c κ < Interval.entropySurplus θ := by
  obtain ⟨c, hc, hc4, hs⟩ := interval_scalar_Phi hθ
  obtain ⟨κ, hκ, hscalar⟩ := exists_exponent_gt_one (lt_of_le_of_lt (le_max_left _ _) hc).le hs
  exact ⟨c, κ, hc, hc4, hκ, hscalar⟩

end Collatz.TiltedSyracuseLaws.Potential
