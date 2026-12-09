import DleenCollatz.TiltedSyracuseLaws.Envelope

/-!
# The scalar interval of tilts (P12, Theorem `thm:interval`)

This module certifies the scalar conductor/entropy inequality. The deduction
of a density requires the analytic general criterion, which is not assumed or
asserted by this scalar module. The proof uses a rational conductor proportional
to `1/θ`, monotonicity of its margin, and exact rational logarithm bounds.
-/
noncomputable section
open Set
namespace Collatz.TiltedSyracuseLaws.Interval
open Scalar

/-- The endpoint in the manuscript, exactly. -/
def endpoint : ℝ := 68753 / 125000

/-- The rational endpoint conductor printed in P12's point certificates. -/
def endpointConductor : ℝ := 114709499 / 100000000

/-- A single proportional conductor works throughout the whole interval. -/
def conductorScale : ℝ := endpoint * endpointConductor

def conductor (θ : ℝ) : ℝ := conductorScale / θ

def entropySurplus (θ : ℝ) : ℝ := Real.binEntropy θ / θ - Real.log 3

def margin (θ : ℝ) : ℝ := entropySurplus θ - linearIntegralValue (conductor θ)

private theorem log_two_lower_precise :
    (693147180559 / 1000000000000 : ℝ) < Real.log (2 / 1 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 24
  norm_num [Finset.sum_range_succ] at h
  linarith

private theorem log_two_upper_precise :
    Real.log (2 / 1 : ℝ) < (693147180560 / 1000000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (1 / 3 : ℝ)) (by norm_num) (by norm_num) 24
  norm_num [Finset.sum_range_succ] at h
  linarith

private theorem log_three_lower_precise :
    (1098612288668 / 1000000000000 : ℝ) < Real.log (3 / 1 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (2 / 4 : ℝ)) (by norm_num) (by norm_num) 24
  norm_num [Finset.sum_range_succ] at h
  linarith

private theorem log_three_upper_precise :
    Real.log (3 / 1 : ℝ) < (1098612288669 / 1000000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (2 / 4 : ℝ)) (by norm_num) (by norm_num) 24
  norm_num [Finset.sum_range_succ] at h
  linarith

private theorem log_inv_endpoint_lower_precise :
    (597793365344 / 1000000000000 : ℝ) < Real.log (125000 / 68753 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (56247 / 193753 : ℝ)) (by norm_num) (by norm_num) 24
  norm_num [Finset.sum_range_succ] at h
  linarith

private theorem log_inv_endpoint_upper_precise :
    Real.log (125000 / 68753 : ℝ) < (597793365345 / 1000000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (56247 / 193753 : ℝ)) (by norm_num) (by norm_num) 24
  norm_num [Finset.sum_range_succ] at h
  linarith

private theorem log_inv_complement_lower_precise :
    (798561030973 / 1000000000000 : ℝ) < Real.log (125000 / 56247 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (68753 / 181247 : ℝ)) (by norm_num) (by norm_num) 24
  norm_num [Finset.sum_range_succ] at h
  linarith

private theorem log_inv_complement_upper_precise :
    Real.log (125000 / 56247 : ℝ) < (798561030974 / 1000000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (68753 / 181247 : ℝ)) (by norm_num) (by norm_num) 24
  norm_num [Finset.sum_range_succ] at h
  linarith

private theorem log_endpoint_conductor_lower_precise :
    (137232650760 / 1000000000000 : ℝ) < Real.log (114709499 / 100000000 : ℝ) := by
  have h := Real.sum_range_le_log_div (x := (14709499 / 214709499 : ℝ)) (by norm_num) (by norm_num) 12
  norm_num [Finset.sum_range_succ] at h
  linarith

private theorem log_endpoint_conductor_upper_precise :
    Real.log (114709499 / 100000000 : ℝ) < (137232650761 / 1000000000000 : ℝ) := by
  have h := Real.log_div_le_sum_range_add (x := (14709499 / 214709499 : ℝ)) (by norm_num) (by norm_num) 12
  norm_num [Finset.sum_range_succ] at h
  linarith

/-- Exact endpoint conductor inequality, with kernel-checked logarithms. -/
theorem endpoint_conductor_valid : Real.log 2 < conductorScale * Real.log 3 := by
  have h3 := log_three_lower_precise
  have h2 := log_two_upper_precise
  norm_num at h3 h2
  unfold conductorScale endpoint endpointConductor
  linarith

/-- Exact endpoint entropy margin; this is a strict rationally certified bound. -/
theorem endpoint_margin_pos : 0 < margin endpoint := by
  have h2 := log_two_lower_precise
  have h3 := log_three_upper_precise
  have ht := log_inv_endpoint_lower_precise
  have hq := log_inv_complement_lower_precise
  have hc := log_endpoint_conductor_upper_precise
  norm_num only [div_one] at h2 h3
  have hlogt : Real.log (68753 / 125000 : ℝ) =
      -Real.log (125000 / 68753 : ℝ) := by
    rw [show (68753 / 125000 : ℝ) = (125000 / 68753 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hlogq : Real.log (56247 / 125000 : ℝ) =
      -Real.log (125000 / 56247 : ℝ) := by
    rw [show (56247 / 125000 : ℝ) = (125000 / 56247 : ℝ)⁻¹ by norm_num, Real.log_inv]
  have hbudget : (9862339239 / 1000000000000 : ℝ) <
      (114709499 / 100000000 : ℝ) - 1 - Real.log (114709499 / 100000000 : ℝ) := by
    linarith
  have hprod := mul_le_mul h2.le hbudget.le
    (by norm_num : (0 : ℝ) ≤ 9862339239 / 1000000000000)
    (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
  unfold margin entropySurplus conductor conductorScale endpoint endpointConductor
    linearIntegralValue
  norm_num only [Real.binEntropy, show (1 : ℝ) - 68753 / 125000 = 56247 / 125000 by norm_num,
    Real.log_inv, hlogt, hlogq]
  norm_num only at *
  nlinarith

/-- Exact derivative of the entropy per gap. -/
theorem hasDerivAt_entropySurplus {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1) :
    HasDerivAt entropySurplus (Real.log (1 - θ) / θ ^ 2) θ := by
  have h := ((Real.hasDerivAt_binEntropy hθ0.ne' hθ1.ne).div
    (hasDerivAt_id θ) hθ0.ne').sub_const (Real.log 3)
  convert h using 1
  · rfl
  · simp only [id, Real.binEntropy, Real.log_inv]
    field_simp [hθ0.ne']
    ring

/-- Derivative of the closed-form tangent integral. -/
theorem hasDerivAt_linearIntegralValue {c : ℝ} (hc : 0 < c) :
    HasDerivAt linearIntegralValue
      (Real.log 3 - (4 / 3 : ℝ) * Real.log 2 * (1 - 1 / c)) c := by
  have h₁ := ((hasDerivAt_id c).sub_const 1).mul_const (Real.log 3)
  have h₂ := (((hasDerivAt_id c).sub_const 1).sub (Real.hasDerivAt_log hc.ne')).const_mul
    ((4 / 3 : ℝ) * Real.log 2)
  have h := h₁.sub h₂
  have hf : (fun x : ℝ => (x - 1) * Real.log 3 -
      ((4 / 3 : ℝ) * Real.log 2) * ((x - 1) - Real.log x)) = linearIntegralValue := by
    rfl
  change HasDerivAt (fun x : ℝ => (x - 1) * Real.log 3 -
    ((4 / 3 : ℝ) * Real.log 2) * ((x - 1) - Real.log x)) _ c at h
  rw [hf] at h
  convert h using 1; ring

/-- Its derivative is nonpositive on the full certified interval. -/
theorem margin_antitone : AntitoneOn margin (Icc (1 / 2 : ℝ) endpoint) := by
  apply antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc _ _)
    (f' := fun θ => Real.log (1 - θ) / θ ^ 2 -
      (Real.log 3 - (4 / 3 : ℝ) * Real.log 2 * (1 - 1 / conductor θ)) *
        ((0 * θ - conductorScale * 1) / θ ^ 2))
  · change ContinuousOn (fun θ => entropySurplus θ - linearIntegralValue (conductor θ)) _
    apply ContinuousOn.sub
    · intro θ hθ
      exact (hasDerivAt_entropySurplus (by linarith [hθ.1])
        (by have := hθ.2; norm_num [endpoint] at this; linarith)).continuousAt.continuousWithinAt
    · intro θ hθ
      have hθ0 : 0 < θ := by linarith [hθ.1]
      have ha : 0 < conductorScale := by norm_num [conductorScale, endpoint, endpointConductor]
      exact ((hasDerivAt_linearIntegralValue (div_pos ha hθ0)).comp θ
        ((hasDerivAt_const θ conductorScale).div (hasDerivAt_id θ) hθ0.ne')).continuousAt.continuousWithinAt
  · intro θ hθ
    rw [interior_Icc] at hθ
    have hθ0 : 0 < θ := by linarith [hθ.1]
    have hθ1 : θ < 1 := by norm_num [endpoint] at hθ; linarith [hθ.2]
    have ha : 0 < conductorScale := by norm_num [conductorScale, endpoint, endpointConductor]
    have hc : 0 < conductor θ := div_pos ha hθ0
    have hd := (hasDerivAt_entropySurplus hθ0 hθ1).sub
      ((hasDerivAt_linearIntegralValue hc).comp θ ((hasDerivAt_const θ conductorScale).div
        (hasDerivAt_id θ) hθ0.ne'))
    exact hd.hasDerivWithinAt
  · intro θ hθ
    rw [interior_Icc] at hθ
    have hθ0 : 0 < θ := by linarith [hθ.1]
    have hq : 0 < 1 - θ := by norm_num [endpoint] at hθ; linarith [hθ.2]
    have hl : Real.log (1 - θ) ≤ -Real.log 2 := by
      have h := Real.log_le_log hq (show 1 - θ ≤ (2 : ℝ)⁻¹ by linarith [hθ.1])
      simpa using h
    change Real.log (1 - θ) / θ ^ 2 -
      (Real.log 3 - (4 / 3 : ℝ) * Real.log 2 * (1 - 1 / conductor θ)) *
        ((0 * θ - conductorScale * 1) / θ ^ 2) ≤ 0
    have he : Real.log (1 - θ) / θ ^ 2 -
      (Real.log 3 - (4 / 3 : ℝ) * Real.log 2 * (1 - 1 / conductor θ)) *
        ((0 * θ - conductorScale * 1) / θ ^ 2) =
      (Real.log (1 - θ) + conductorScale * Real.log 3 -
        (4 / 3 : ℝ) * Real.log 2 * (conductorScale - θ)) / θ ^ 2 := by
      unfold conductor
      have ha : conductorScale ≠ 0 := by norm_num [conductorScale, endpoint, endpointConductor]
      field_simp [hθ0.ne', ha]
      ring
    rw [he]
    apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg _)
    have hdiff : (49 / 1000 : ℝ) ≤ conductorScale - θ := by
      norm_num [conductorScale, endpoint, endpointConductor] at *
      linarith [hθ.2]
    have hp := mul_le_mul log_two_lower.le hdiff (by norm_num : (0 : ℝ) ≤ 49 / 1000)
      (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 2))
    have hu : conductorScale * Real.log 3 ≤ conductorScale * (10987 / 10000 : ℝ) :=
      mul_le_mul_of_nonneg_left log_three_upper.le (by norm_num [conductorScale, endpoint, endpointConductor])
    norm_num [conductorScale, endpoint, endpointConductor] at hu
    norm_num [conductorScale, endpoint, endpointConductor] at *
    nlinarith [log_two_lower]

/-- Theorem `thm:interval`, its complete scalar assertion. -/
theorem scalar_interval {θ : ℝ} (hθ : θ ∈ Icc (1 / 2 : ℝ) endpoint) :
    ∃ c : ℝ, Real.log 2 / (θ * Real.log 3) < c ∧ c ≤ 4 / 3 ∧
      1 < c ∧ linearIntegralValue c < entropySurplus θ := by
  have hθ0 : 0 < θ := by linarith [hθ.1]
  have h3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  refine ⟨conductor θ, ?_, ?_, ?_, ?_⟩
  · apply (div_lt_iff₀ (mul_pos hθ0 h3)).mpr
    unfold conductor
    have he : conductorScale / θ * (θ * Real.log 3) = conductorScale * Real.log 3 := by
      field_simp
    rw [he]
    exact endpoint_conductor_valid
  · unfold conductor
    apply (div_le_iff₀ hθ0).mpr
    norm_num [conductorScale, endpoint, endpointConductor] at *
    linarith [hθ.1]
  · unfold conductor
    apply (lt_div_iff₀ hθ0).mpr
    norm_num [conductorScale, endpoint, endpointConductor] at *
    linarith [hθ.2]
  · have h := margin_antitone hθ (show endpoint ∈ Icc (1 / 2 : ℝ) endpoint by
      norm_num [endpoint]) hθ.2
    have hp := lt_of_lt_of_le endpoint_margin_pos h
    exact sub_pos.mp hp

end Collatz.TiltedSyracuseLaws.Interval
