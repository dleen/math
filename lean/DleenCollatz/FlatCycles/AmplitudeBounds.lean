import DleenCollatz.FlatCycles.AmplitudePreparation

/-! # The explicit head and spread bounds for narrow-amplitude cycles -/
namespace Collatz.FlatCycles.OddCycle
open Tails
noncomputable section
variable {R : ℕ} [NeZero R]

theorem amplitude_eta_lt_tau : logTwo ((243/100)/2) < (281/1000 : ℝ) := by
  have he : logTwo ((243/100)/2) = logTwo (243/100)-1 := by
    unfold logTwo
    rw [Real.log_div (by norm_num) (by norm_num)]
    field_simp
  rw [he]
  linarith only [log_amplitude_constant]

/-- Both head bounds and the spread bound in `eq:head`, using the internal descent check. -/
theorem amplitude_head_bounds (C : OddCycle R) (hR : R ≠ 1)
    (hamp : C.amplitude ≤ 243/100) :
    C.normalizedDefect < 1 ∧
    C.normalizedDefect < (143/207 : ℝ)*R/(3*((R : ℝ)-2)) ∧
    C.normalizedDefect < (R : ℝ)*(100/69)/(3*399327) ∧
    (C.maxState : ℝ)-C.minState < (143/207 : ℝ)*R/C.normalizedDefect := by
  have hR3 : (3 : ℝ) ≤ R := by exact_mod_cast C.nontrivial_period_ge_three hR
  have hR2 : 0 < (R : ℝ)-2 := by linarith only [hR3]
  have hD := C.normalizedDefect_pos
  have hL : (69/100 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hLpos : 0 < Real.log (2 : ℝ) := by linarith only [hL]
  have hwidth := (div_le_iff₀ (Nat.cast_pos.mpr C.minState_pos)).mp hamp
  have hp := C.packing_bounds (C.nontrivial_period_ge_three hR) C.minState_pos
    (fun j => ⟨C.minState_le j, C.le_maxState j⟩) hwidth
  have hpack := (lt_div_iff₀ (show 0 < 9*((R : ℝ)-2)*Real.log 2 by positivity)).mp hp.1
  have hlower := mul_pos (show 0 < C.normalizedDefect*9*((R : ℝ)-2) by positivity)
    (sub_pos.mpr hL)
  have hhead : C.normalizedDefect < (143/207 : ℝ)*R/(3*((R : ℝ)-2)) := by
    apply (lt_div_iff₀ (show 0 < 3*((R : ℝ)-2) by positivity)).mpr
    nlinarith only [hpack, hlower]
  have hheadclear := (lt_div_iff₀ (show 0 < 3*((R : ℝ)-2) by positivity)).mp hhead
  have hone : C.normalizedDefect < 1 := by nlinarith only [hheadclear, hR3]
  have hmin := C.log_defect_min_bound (lo := 399327) (by decide)
    (fun j => (C.state_gt_checked hR j).le)
  have hidentity : C.normalizedDefect*Real.log 2 =
      (C.period : ℝ)*Real.log 2-R*Real.log 3 := by
    unfold normalizedDefect
    field_simp
  rw [← hidentity] at hmin
  have hhead₂ : C.normalizedDefect < (R : ℝ)*(100/69)/(3*399327) := by
    have hh := mul_lt_mul_of_pos_left hL hD
    linarith only [hh, hmin]
  have hspan0 : (0 : ℝ) ≤ C.maxState-C.minState := by
    have hh : (C.minState : ℝ) ≤ C.maxState := by exact_mod_cast C.minState_le C.maxIndex
    linarith
  have hspan := (lt_div_iff₀ (show 0 < 3*C.normalizedDefect*Real.log 2 by positivity)).mp hp.2
  have hspanlower := mul_nonneg hspan0
    (show 0 ≤ 3*C.normalizedDefect*(Real.log 2-69/100) by positivity)
  refine ⟨hone, hhead, hhead₂, (lt_div_iff₀ hD).mpr ?_⟩
  nlinarith only [hspan, hspanlower]

end
end Collatz.FlatCycles.OddCycle
