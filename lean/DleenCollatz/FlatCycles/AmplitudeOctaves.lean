import DleenCollatz.FlatCycles.AmplitudeCounting
import DleenCollatz.FlatCycles.FiniteAmplitude
import DleenCollatz.FlatCycles.ContinuedFractionCertificates
import DleenCollatz.FlatCycles.SpacingFar

/-! # The amplitude octave cover from `2^60` through `2^2380` -/
namespace Collatz.FlatCycles.AmplitudeOctaves
open OddCycle RotationCount ContinuedFractionCover
set_option maxHeartbeats 0
set_option maxRecDepth 100000

def window (n : ℕ) : ℕ := 2*(n+1)/3+1
def gridBlocks (ell : ℕ) : ℕ := (window (2*ell+14)+40)/41

/-- These 2320 exact octave comparisons replace logarithmic rounding estimates. -/
theorem octave_budgets : ∀ ell ∈ Finset.Ico 60 2380,
    window (ell+7)*2^(window (ell+7)) < 2^ell ∧
    window (2*ell+14)+64 ≤ 2^ell ∧
    (window (2*ell+14) : ℚ)/41 ≤ gridBlocks ell ∧
    2*window (2*ell+14)*2^(14*gridBlocks ell) < 2^ell := by decide +kernel

theorem grid_approximation : |Real.log 3/Real.log 2-(65/41 : ℝ)| < 1/(41 : ℝ)^2 := by
  have hβ := FiniteAmplitude.beta_enclosed
  have hlo : (65/41 : ℝ)-1/41^2 < (FiniteAmplitude.betaLo : ℝ)/FiniteAmplitude.scale := by
    norm_num [FiniteAmplitude.betaLo, FiniteAmplitude.scale]
  have hhi : (FiniteAmplitude.betaHi : ℝ)/FiniteAmplitude.scale < (65/41 : ℝ)+1/41^2 := by
    norm_num [FiniteAmplitude.betaHi, FiniteAmplitude.scale]
  exact abs_lt.mpr ⟨by linarith only [hlo, hβ.1], by linarith only [hhi, hβ.2]⟩

theorem grid_visits (ell : ℕ) (hell : ell ∈ Finset.Ico 60 2380) :
    maxVisits (Real.log 3/Real.log 2) (window (2*ell+14)) (281/1000+1/32) ≤ 14*gridBlocks ell := by
  have hq : (0 : ℕ) < 41 := by decide
  have hcop : IsCoprime (41 : ℤ) 65 := by decide
  have hgrid := reduced_rational_grid 65 hq hcop (by norm_num : (0 : ℝ) < 281/1000+1/32)
    (by simpa only [Int.cast_ofNat, Nat.cast_ofNat] using grid_approximation) (window (2*ell+14))
  have hceil : ⌈(window (2*ell+14) : ℝ)/41⌉₊ ≤ gridBlocks ell := by
    apply Nat.ceil_le.mpr
    have hh := (Rat.cast_le (K := ℝ)).mpr (octave_budgets ell hell).2.2.1
    push_cast at hh
    exact hh
  have hwidth : ⌈((281/1000+1/32 : ℝ)*41)⌉₊+1 ≤ 14 := by norm_num
  exact hgrid.trans (by nlinarith only [Nat.mul_le_mul hceil hwidth])

theorem window_clock {R n : ℕ} [NeZero R] (C : OddCycle R) :
    (n+1)*R ≤ window n*C.period := by
  have hw : 2*(n+1) < 3*window n := by unfold window; omega
  have hslope := C.three_odd_lt_two_period
  have hmul₁ := Nat.mul_lt_mul_of_pos_right hw C.period_pos
  have hmul₂ := Nat.mul_lt_mul_of_pos_left hslope (show 0 < n+1 by omega)
  nlinarith only [hmul₁, hmul₂]

theorem span_of_real {R n : ℕ} [NeZero R] (C : OddCycle R)
    (h : (C.maxState : ℝ)-C.minState < (2 : ℝ)^n) : C.maxState-C.minState < 2^n := by
  have he : ((C.maxState-C.minState : ℕ) : ℝ) = (C.maxState : ℝ)-C.minState :=
    Nat.cast_sub (show C.minState ≤ C.maxState from C.minState_le C.maxIndex)
  rw [← he] at h
  exact_mod_cast h

/-- Each whole octave is excluded, with no Salikhov assumption. -/
theorem excludes_octave {R ell : ℕ} [NeZero R] (C : OddCycle R) (hR : R ≠ 1)
    (hell : ell ∈ Finset.Ico 60 2380) (hlo : 2^ell ≤ R) (hhi : R < 2^(ell+1))
    (htop : R < 2^2380) (hamp : C.amplitude ≤ 243/100) : False := by
  have hRp : (0 : ℝ) < R := Nat.cast_pos.mpr (NeZero.pos R)
  have hD := C.normalizedDefect_pos
  have hspan0 : (0 : ℝ) ≤ C.maxState-C.minState := by
    have hh : (C.minState : ℝ) ≤ C.maxState := by exact_mod_cast C.minState_le C.maxIndex
    linarith only [hh]
  have hspread := (C.amplitude_head_bounds hR hamp).2.2.2
  have hspread' := (lt_div_iff₀ hD).mp hspread
  have hRhi : (R : ℝ) < (2 : ℝ)^(ell+1) := by exact_mod_cast hhi
  have hRlo : (2 : ℝ)^ell ≤ R := by exact_mod_cast hlo
  have h60 : 60 ≤ ell := (Finset.mem_Ico.mp hell).1
  have h64 : (64 : ℝ) ≤ R := by
    have hp : 64 ≤ (2 : ℕ)^ell := (by decide : 64 ≤ (2 : ℕ)^60).trans
      (Nat.pow_le_pow_right (by decide) h60)
    exact_mod_cast hp.trans hlo
  by_cases hlarge : (1/64 : ℝ) < C.normalizedDefect
  · have hprod := mul_nonneg hspan0 (sub_nonneg.mpr hlarge.le)
    have hbound : (C.maxState : ℝ)-C.minState < 64*(R : ℝ) := by
      nlinarith only [hspread', hprod, hRp]
    have hpow : (2 : ℝ)^(ell+7) = 64*(2 : ℝ)^(ell+1) := by
      rw [show ell+7 = (ell+1)+6 by omega, pow_add]
      norm_num
      ring
    have hspan := span_of_real C (n := ell+7) (by rw [hpow]; linarith only [hbound, hRhi])
    have hcount := C.amplitude_unrestricted_prefix hR hamp (window_clock C) hspan
    exact (not_lt_of_ge (hlo.trans hcount)) (octave_budgets ell hell).1
  · have hsmall : C.normalizedDefect ≤ 1/64 := le_of_not_gt hlarge
    have hgap := finite_period_gap (R := R) (by exact_mod_cast (by linarith only [h64] : (2 : ℝ) ≤ R)) htop (C.period : ℤ)
    simp only [Int.cast_natCast] at hgap
    change 1/(3310*(R : ℝ)) < |C.normalizedDefect| at hgap
    rw [abs_of_pos hD] at hgap
    have hgap' := (div_lt_iff₀ (show (0 : ℝ) < 3310*(R : ℝ) by positivity)).mp hgap
    have hrecip : 1/C.normalizedDefect < 3310*(R : ℝ) := by
      apply (div_lt_iff₀ hD).mpr
      nlinarith only [hgap']
    have hrat := mul_lt_mul_of_pos_left hrecip (show 0 < (143/207 : ℝ)*R by positivity)
    have hbound : (C.maxState : ℝ)-C.minState < 4096*(R : ℝ)^2 := by
      have hR2 : 0 < (R : ℝ)^2 := sq_pos_of_pos hRp
      simp only [div_eq_mul_inv] at hrat hspread
      nlinarith only [hrat, hspread, hR2]
    have hRsq : (R : ℝ)^2 < ((2 : ℝ)^(ell+1))^2 := by
      have hh := mul_pos (sub_pos.mpr hRhi)
        (show 0 < (2 : ℝ)^(ell+1)+(R : ℝ) by positivity)
      nlinarith only [hh]
    have hpow : (2 : ℝ)^(2*ell+14) = 4096*((2 : ℝ)^(ell+1))^2 := by
      rw [← pow_mul, show 2*ell+14 = (ell+1)*2+12 by omega, pow_add]
      norm_num
      ring
    have hspan := span_of_real C (n := 2*ell+14) (by rw [hpow]; linarith only [hbound, hRsq])
    let M := window (2*ell+14)
    let u : ℝ := 281/1000+C.normalizedDefect+1/(R : ℝ)
    have hm : 0 < M := by dsimp [M, window]; omega
    have hMsize : (M : ℝ)+64 ≤ R := by
      have hh := (octave_budgets ell hell).2.1.trans hlo
      exact_mod_cast hh
    have hwidth : u+(M : ℝ)*C.normalizedDefect/R ≤ 281/1000+1/32 := by
      have hp := mul_le_mul_of_nonneg_right hsmall (show 0 ≤ (M : ℝ)+R by positivity)
      have he : u+(M : ℝ)*C.normalizedDefect/R =
          281/1000+(((R : ℝ)+M)*C.normalizedDefect+1)/R := by
        dsimp [u]
        field_simp
        ring
      rw [he]
      apply add_le_add (le_refl (281/1000 : ℝ))
      apply (div_le_iff₀ hRp).mpr
      nlinarith only [hp, hMsize]
    have hab : (C.period : ℝ)/R = Real.log 3/Real.log 2+C.normalizedDefect/R := by
      unfold normalizedDefect
      field_simp
      ring
    have hmove := moving_slope (J := M) (m := M) (NeZero.pos R) hD.le le_rfl hab le_rfl u
    have hmax := hmove.trans ((max_mono_width _ _ hwidth).trans (grid_visits ell hell))
    have hu : Tails.logTwo ((243/100)/2)+C.normalizedDefect+1/(R : ℝ) ≤ u := by
      dsimp [u]
      linarith only [amplitude_eta_lt_tau]
    have hu1 : u ≤ 1 := by
      have hnonneg : 0 ≤ (M : ℝ)*C.normalizedDefect/R := by positivity
      linarith only [hwidth, hnonneg]
    have hcount := C.amplitude_prefix_of_visits hR hamp hm (window_clock C) hspan hu hu1 hmax
    have hbudget := (octave_budgets ell hell).2.2.2
    exact (not_lt_of_ge (hlo.trans hcount)) hbudget

end Collatz.FlatCycles.AmplitudeOctaves

namespace Collatz.FlatCycles.OddCycle
variable {R : ℕ} [NeZero R]

/-- The complete octave range, proved with the kernel-checked CF and rotation-grid covers. -/
theorem amplitude_octave_periods (C : OddCycle R) (hR : R ≠ 1)
    (hlo : 2^60 ≤ R) (hhi : R < 2^2380) : (243/100 : ℝ) < C.amplitude := by
  let ell := Nat.log 2 R
  have hpowlo : 2^ell ≤ R := Nat.pow_log_le_self 2 (NeZero.ne R)
  have hpowhi : R < 2^(ell+1) := Nat.lt_pow_succ_log_self (by decide) R
  have helllo : 60 ≤ ell := (Nat.le_log_iff_pow_le (by decide) (NeZero.ne R)).mpr hlo
  have hellhi : ell < 2380 := by
    by_contra h
    have hh := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 2380 ≤ ell by omega)
    omega
  by_contra hn
  exact AmplitudeOctaves.excludes_octave C hR (Finset.mem_Ico.mpr ⟨helllo, hellhi⟩)
    hpowlo hpowhi hhi (le_of_not_gt hn)

end Collatz.FlatCycles.OddCycle
