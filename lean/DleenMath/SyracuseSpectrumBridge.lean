import Mathlib

/-!
# Scalar and analytic checks for the Syracuse spectrum

The spectrum formula on its open branch has a strictly decreasing derivative.
Its endpoint value is bounded by an exact integer comparison of powers.
-/

namespace DleenMath.SyracuseSpectrumBridge

open Set
open scoped Topology

noncomputable section

theorem peak_scaling_short_clock : (4 / 9 : ℚ) * (13 / 10) ^ 3 < 1 := by norm_num

theorem peak_scaling_long_clock : (523 / 500 : ℚ) ^ 2 * (65 / 67) ^ 3 < 1 := by norm_num

theorem peak_scaling_parameter_range :
    (8 / 15 : ℚ) < 13 / 20 ∧ (13 / 20 : ℚ) < 2 / 3 := by norm_num

theorem depth_eight_short_clock : (2 / 3 : ℚ) * (6 / 5) ^ 2 < 1 := by norm_num

theorem depth_eight_long_clock : (5 : ℚ) * (9 / 10) ^ 16 < 1 := by norm_num

def entropy (s : ℝ) : ℝ := s * Real.log s - (s - 1) * Real.log (s - 1)

def ell : ℝ := Real.log 2 / Real.log 3

def spectrum (α : ℝ) : ℝ := entropy (α / ell) / Real.log 3

def alphaC : ℝ := (4 / 3) * ell

private theorem log_two_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
private theorem log_three_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
private theorem ell_pos : 0 < ell := div_pos log_two_pos log_three_pos

private theorem ell_lt_one : ell < 1 := by
  have hlog : Real.log 2 < Real.log 3 :=
    Real.strictMonoOn_log (by norm_num) (by norm_num) (by norm_num)
  exact (div_lt_one log_three_pos).mpr hlog

private theorem hasDerivAt_entropy {s : ℝ} (hs : 1 < s) :
    HasDerivAt entropy (Real.log (s / (s - 1))) s := by
  have hs0 : 0 < s := by linarith
  have ht : 0 < s - 1 := sub_pos.mpr hs
  have ha := (hasDerivAt_id s).mul (Real.hasDerivAt_log hs0.ne')
  have hb := (hasDerivAt_id s).sub_const 1
  have hc := hb.mul ((Real.hasDerivAt_log ht.ne').comp s hb)
  convert ha.sub hc using 1 <;> try rfl
  rw [Real.log_div hs0.ne' ht.ne']
  dsimp
  field_simp
  ring

/-- The derivative on the open branch of the spectrum. -/
theorem hasDerivAt_spectrum {α : ℝ} (hα : ell < α) :
    HasDerivAt spectrum (Real.log ((α / ell) / (α / ell - 1)) / Real.log 2) α := by
  have hs : 1 < α / ell := (lt_div_iff₀ ell_pos).mpr (by simpa using hα)
  have hh := ((hasDerivAt_entropy hs).comp α ((hasDerivAt_id α).div_const ell)).div_const
    (Real.log 3)
  convert hh using 1 <;> try rfl
  dsimp [ell]
  field_simp [log_two_pos.ne', log_three_pos.ne']

theorem deriv_spectrum {α : ℝ} (hα : ell < α) :
    deriv spectrum α = Real.log ((α / ell) / (α / ell - 1)) / Real.log 2 :=
  (hasDerivAt_spectrum hα).deriv

private theorem ell_lt_alphaC : ell < alphaC := by
  dsimp [alphaC]
  linarith [ell_pos]

private theorem alphaC_div_ell : alphaC / ell = 4 / 3 := by
  simp [alphaC, ell_pos.ne']

theorem spectrum_alphaC : spectrum alphaC = 2 * alphaC - 1 := by
  have h4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    norm_num
  have hsub : (4 / 3 : ℝ) - 1 = 1 / 3 := by norm_num
  rw [spectrum, alphaC_div_ell, entropy, hsub,
    Real.log_div (by norm_num : (4 : ℝ) ≠ 0) (by norm_num : (3 : ℝ) ≠ 0), h4,
    Real.log_div one_ne_zero (by norm_num : (3 : ℝ) ≠ 0), Real.log_one]
  unfold alphaC ell
  field_simp [log_three_pos.ne']
  ring

theorem deriv_spectrum_alphaC : deriv spectrum alphaC = 2 := by
  rw [deriv_spectrum ell_lt_alphaC, alphaC_div_ell,
    show (4 / 3 : ℝ) / (4 / 3 - 1) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
  field_simp [log_two_pos.ne']
  norm_num

private theorem strictAntiOn_deriv_spectrum : StrictAntiOn (deriv spectrum) (Ioi ell) := by
  intro a ha b hb hab
  have ha' : 1 < a / ell := (lt_div_iff₀ ell_pos).mpr (by simpa using ha)
  have hb' : 1 < b / ell := (lt_div_iff₀ ell_pos).mpr (by simpa using hb)
  have hdiv := div_lt_div_of_pos_right hab ell_pos
  rw [deriv_spectrum hb, deriv_spectrum ha]
  apply div_lt_div_of_pos_right _ log_two_pos
  apply Real.strictMonoOn_log (by simp only [mem_Ioi]; positivity) (by simp only [mem_Ioi]; positivity)
  apply (div_lt_div_iff₀ (sub_pos.mpr hb') (sub_pos.mpr ha')).mpr
  linarith only [hdiv]

theorem strictConcaveOn_spectrum : StrictConcaveOn ℝ (Ioi ell) spectrum := by
  apply StrictAntiOn.strictConcaveOn_of_deriv (convex_Ioi ell)
    (fun _ h => (hasDerivAt_spectrum h).continuousAt.continuousWithinAt)
  simpa only [interior_Ioi] using strictAntiOn_deriv_spectrum

/-- The line through the corner with slope two strictly bounds the branch above the corner. -/
theorem spectrum_lt_tangent {α : ℝ} (hα : alphaC < α) : spectrum α < 2 * α - 1 := by
  have hc : ContinuousOn spectrum (Icc alphaC α) :=
    fun x hx => (hasDerivAt_spectrum (ell_lt_alphaC.trans_le hx.1)).continuousAt.continuousWithinAt
  have hd : DifferentiableOn ℝ spectrum (Ioo alphaC α) :=
    fun x hx => (hasDerivAt_spectrum (ell_lt_alphaC.trans hx.1)).differentiableAt.differentiableWithinAt
  obtain ⟨c, hc', hs⟩ := exists_deriv_eq_slope spectrum hα hc hd
  have hlt : deriv spectrum c < deriv spectrum alphaC :=
    strictAntiOn_deriv_spectrum ell_lt_alphaC (ell_lt_alphaC.trans hc'.1) hc'.1
  rw [deriv_spectrum_alphaC, hs, div_lt_iff₀ (sub_pos.mpr hα), spectrum_alphaC] at hlt
  linarith

/-- The endpoint of the analytic branch lies strictly below 0.96. -/
theorem spectrum_one_lt : spectrum 1 < (96 : ℝ) / 100 := by
  have hlt : 17 * Real.log 3 < 27 * Real.log 2 := by
    have hnat : (3 : ℕ) ^ 17 < 2 ^ 27 := by decide
    have hreal : ((3 : ℝ) ^ (17 : ℕ)) < (2 : ℝ) ^ (27 : ℕ) := by exact_mod_cast hnat
    simpa only [Real.log_pow, Nat.cast_ofNat] using
      Real.strictMonoOn_log (pow_pos (by norm_num : (0 : ℝ) < 3) 17)
        (pow_pos (by norm_num : (0 : ℝ) < 2) 27) hreal
  have ha : (1 : ℝ) / ell < 27 / 17 := by
    rw [ell, one_div_div, div_lt_iff₀ log_two_pos]
    linarith
  have hmono : StrictMonoOn entropy (Ioi 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioi 1)
      (fun x hx => (hasDerivAt_entropy hx).continuousAt.continuousWithinAt) ?_
    rw [interior_Ioi]
    intro x hx
    rw [(hasDerivAt_entropy hx).deriv]
    apply Real.log_pos
    exact (lt_div_iff₀ (sub_pos.mpr hx)).mpr (by linarith)
  have hupper := hmono (by
    change 1 < (1 : ℝ) / ell
    exact (lt_div_iff₀ ell_pos).mpr (by simpa using ell_lt_one)) (by norm_num : (27 : ℝ) / 17 ∈ Ioi 1) ha
  have hp : 25 * (27 * Real.log 27 - 17 * Real.log 17 - 10 * Real.log 10) <
      408 * Real.log 3 := by
    have hnat : ((27 : ℕ) ^ 27) ^ 25 < ((17 : ℕ) ^ 17) ^ 25 * ((10 : ℕ) ^ 10) ^ 25 * ((3 : ℕ) ^ 17) ^ 24 := by
      decide
    have hnum : ((((27 : ℕ) ^ 27) ^ 25 : ℕ) : ℝ) <
        ((((17 : ℕ) ^ 17) ^ 25 * ((10 : ℕ) ^ 10) ^ 25 * ((3 : ℕ) ^ 17) ^ 24 : ℕ) : ℝ) :=
      Nat.cast_lt.mpr hnat
    have hp1 : (0 : ℝ) < ((((27 : ℕ) ^ 27) ^ 25 : ℕ) : ℝ) := by positivity
    have hp2 : (0 : ℝ) < ((((17 : ℕ) ^ 17) ^ 25 * ((10 : ℕ) ^ 10) ^ 25 * ((3 : ℕ) ^ 17) ^ 24 : ℕ) : ℝ) := by
      positivity
    have hlog := Real.strictMonoOn_log hp1 hp2 hnum
    have hlhs : Real.log ((((27 : ℕ) ^ 27) ^ 25 : ℕ) : ℝ) = 25 * (27 * Real.log 27) := by
      rw [Nat.cast_pow, Nat.cast_pow, Real.log_pow, Real.log_pow]
      norm_num
    have hrhs : Real.log ((((17 : ℕ) ^ 17) ^ 25 * ((10 : ℕ) ^ 10) ^ 25 * ((3 : ℕ) ^ 17) ^ 24 : ℕ) : ℝ) =
        25 * (17 * Real.log 17 + 10 * Real.log 10) + 408 * Real.log 3 := by
      have ha : (0 : ℝ) < ((((17 : ℕ) ^ 17) ^ 25 : ℕ) : ℝ) := by positivity
      have hb : (0 : ℝ) < ((((10 : ℕ) ^ 10) ^ 25 : ℕ) : ℝ) := by positivity
      have hc : (0 : ℝ) < ((((3 : ℕ) ^ 17) ^ 24 : ℕ) : ℝ) := by positivity
      rw [Nat.cast_mul, Nat.cast_mul, Real.log_mul (mul_pos ha hb).ne' hc.ne',
        Real.log_mul ha.ne' hb.ne',
        Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow, Nat.cast_pow,
        Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
      norm_num; ring
    rw [hlhs, hrhs] at hlog
    linarith
  have hbound : entropy (27 / 17) < (96 / 100 : ℝ) * Real.log 3 := by
    rw [entropy, show (27 / 17 : ℝ) - 1 = 10 / 17 by norm_num,
      Real.log_div (by norm_num : (27 : ℝ) ≠ 0) (by norm_num : (17 : ℝ) ≠ 0),
      Real.log_div (by norm_num : (10 : ℝ) ≠ 0) (by norm_num : (17 : ℝ) ≠ 0)]
    linarith only [hp]
  exact (div_lt_iff₀ log_three_pos).mpr (hupper.trans hbound)

theorem spectrum_tendsto_from_below :
    Filter.Tendsto spectrum (𝓝[<] (1 : ℝ)) (𝓝 (spectrum 1)) :=
  (hasDerivAt_spectrum ell_lt_one).continuousAt.continuousWithinAt

theorem spectrum_endpoint_gap : spectrum 1 < 1 :=
  spectrum_one_lt.trans (by norm_num)

end

end DleenMath.SyracuseSpectrumBridge
