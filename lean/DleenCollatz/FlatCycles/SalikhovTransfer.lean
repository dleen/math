import DleenCollatz.FlatCycles.Size
import DleenCollatz.FlatCycles.Certificates

/-!
# Paper 20: the effective Salikhov input and its actual-cycle consumers

The hypothesis is the all-height, explicit two-log estimate used in Appendix A.
An asymptotic irrationality exponent alone does not give its displayed constant
or its range. The structure makes that distinction part of the interface.
-/

namespace Collatz.FlatCycles

noncomputable section

set_option exponentiation.threshold 1024

/-- Exact effective arithmetic input from Appendix A, before the exponential
transfer. No cycle-exclusion conclusion or finite-cover assertion is a field. -/
structure EffectiveSalikhovInput : Prop where
  linear_form : ∀ K R : ℕ, 0 < R → R ≤ K → K ≤ 2*R →
    1/(2*(171108 : ℝ)^3*(R : ℝ)^((32 : ℝ)/7)) ≤
      |(K : ℝ)*Real.log 2-(R : ℝ)*Real.log 3|

namespace EffectiveSalikhovInput

private theorem near_level_bounds {K R : ℕ} (_hR : 0 < R)
    (hlo : 3^R < 2^K) (hhi : 2^K < 2*3^R) : R ≤ K ∧ K ≤ 2*R := by
  constructor
  · by_contra h
    have hKR : K < R := by omega
    have h23 : 2^R ≤ 3^R := Nat.pow_le_pow_left (by decide) R
    have hpow : 2^K ≤ 2^R := Nat.pow_le_pow_right (by decide) hKR.le
    omega
  · by_contra h
    have hKR : 2*R+1 ≤ K := by omega
    have hpow : 2^(2*R+1) ≤ 2^K := Nat.pow_le_pow_right (by decide) hKR
    have h34 : 3^R ≤ 4^R := Nat.pow_le_pow_left (by decide) R
    have he : (2 : ℕ)^(2*R+1) = 2*4^R := by
      rw [pow_add, pow_mul]
      norm_num
      ring
    rw [he] at hpow
    omega

/-- Equation `eq:salinput`, with its full integer-clock range and exact constant. -/
theorem ratio_bound (H : EffectiveSalikhovInput) {K R : ℕ} (hR : 0 < R)
    (hgap : 3^R < 2^K) :
    ((2 : ℕ)^K : ℝ)/(2^K-3^R : ℕ) ≤
      (2 : ℝ)^55*(R : ℝ)^((32 : ℝ)/7) := by
  let p : ℝ := ((2 : ℕ)^K : ℝ)
  let t : ℝ := ((3 : ℕ)^R : ℝ)
  let D : ℝ := ((2^K-3^R : ℕ) : ℝ)
  let v : ℝ := (R : ℝ)^((32 : ℝ)/7)
  have hRp : (0 : ℝ) < R := Nat.cast_pos.mpr hR
  have hp : 0 < p := by dsimp [p]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have hD : 0 < D := by dsimp [D]; exact_mod_cast Nat.sub_pos_of_lt hgap
  have hDt : D+t = p := by dsimp [D, p, t]; exact_mod_cast Nat.sub_add_cancel hgap.le
  have hv : 1 ≤ v := Real.one_le_rpow (by exact_mod_cast hR : (1 : ℝ) ≤ R) (by norm_num)
  by_cases hfar : 2*3^R ≤ 2^K
  · have hh : 2*t ≤ p := by dsimp [p, t]; exact_mod_cast hfar
    have hratio : p/D ≤ 2 := (div_le_iff₀ hD).mpr (by linarith)
    change p/D ≤ (2 : ℝ)^55*v
    nlinarith [show (2 : ℝ) ≤ 2^55 by norm_num]
  · have hnear : 2^K < 2*3^R := lt_of_not_ge hfar
    obtain ⟨hRK, hKR⟩ := near_level_bounds hR hgap hnear
    have hlow := H.linear_form K R hR hRK hKR
    have hpt : t < p := by dsimp [p, t]; exact_mod_cast hgap
    have hpt2 : p < 2*t := by dsimp [p, t]; exact_mod_cast hnear
    have hlog : Real.log (p/t) = (K : ℝ)*Real.log 2-(R : ℝ)*Real.log 3 := by
      rw [Real.log_div hp.ne' ht.ne']
      dsimp [p, t]
      rw [Real.log_pow, Real.log_pow]
    have hlogpos : 0 < Real.log (p/t) := Real.log_pos ((one_lt_div ht).mpr hpt)
    rw [← hlog, abs_of_pos hlogpos] at hlow
    have hloglt := Real.log_lt_sub_one_of_pos (div_pos hp ht)
      (ne_of_gt ((one_lt_div ht).mpr hpt))
    have hupper : Real.log (p/t) < D/t := by
      have he : p/t-1 = D/t := by field_simp; nlinarith
      linarith
    have hcpos : 0 < 2*(171108 : ℝ)^3*v := by positivity
    have hcomp : 1/(2*(171108 : ℝ)^3*v) < D/t := hlow.trans_lt hupper
    have hscale : t < (2*(171108 : ℝ)^3*v)*D := by
      have hh := (div_lt_div_iff₀ hcpos ht).mp hcomp
      nlinarith
    have hratio : p/D < 4*(171108 : ℝ)^3*v := by
      apply (div_lt_iff₀ hD).mpr
      nlinarith
    change p/D ≤ (2 : ℝ)^55*v
    have hconst : 4*(171108 : ℝ)^3 ≤ 2^55 := by norm_num
    have hc := mul_le_mul_of_nonneg_right hconst (by positivity : 0 ≤ v)
    exact hratio.le.trans hc

/-- A cleared, natural-number version of the exact same arithmetic estimate. -/
theorem gap_seven (H : EffectiveSalikhovInput) {K R : ℕ} (hR : 0 < R)
    (hgap : 3^R < 2^K) :
    (2^K)^7 ≤ 2^(55*7)*R^32*(2^K-3^R)^7 := by
  have hh := H.ratio_bound hR hgap
  have hD : (0 : ℝ) < ((2^K-3^R : ℕ) : ℝ) := by exact_mod_cast Nat.sub_pos_of_lt hgap
  have hb := (div_le_iff₀ hD).mp hh
  have hp := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ ((2 : ℕ)^K : ℝ)) hb 7
  have hrpow : ((R : ℝ)^((32 : ℝ)/7))^7 = (R : ℝ)^32 := by
    rw [← Real.rpow_mul_natCast (by positivity)]
    norm_num
  rw [mul_pow, mul_pow, hrpow] at hp
  simp only [← pow_mul] at hp ⊢
  exact_mod_cast hp

end EffectiveSalikhovInput

namespace OddCycle

variable {R : ℕ} [NeZero R]

/-- The all-period actual-cycle size supplier used in the spacing tail. -/
theorem salikhov_height_one_size (C : OddCycle R) (H : EffectiveSalikhovInput)
    (i : ZMod R)
    (hclock : ∀ j < R, C.clock i j*R < j*C.clock i R+2*R) :
    (3*C.state i)^7 < 2^(57*7)*R^39 := by
  have hs := C.height_one_size i hclock
  have hg := H.gap_seven (NeZero.pos R) (C.clock_denominator_pos i)
  have hD : 0 < 2^(C.clock i R)-3^R := Nat.sub_pos_of_lt (C.clock_denominator_pos i)
  have hsp := Nat.pow_lt_pow_left hs (by decide : (7 : ℕ) ≠ 0)
  have hgp := Nat.mul_le_mul_left ((4*R)^7) hg
  have he1 : (3*(2^(C.clock i R)-3^R)*C.state i)^7 =
      (3*C.state i)^7*(2^(C.clock i R)-3^R)^7 := by ring
  have he2 : (4*R*2^(C.clock i R))^7 = (4*R)^7*(2^(C.clock i R))^7 := by ring
  have he3 : (4*R)^7*(2^(55*7)*R^32*(2^(C.clock i R)-3^R)^7) =
      (2^(57*7)*R^39)*(2^(C.clock i R)-3^R)^7 := by ring
  rw [he1, he2] at hsp
  rw [he3] at hgp
  exact Nat.lt_of_mul_lt_mul_right (hsp.trans_le hgp)

end OddCycle
end
end Collatz.FlatCycles
