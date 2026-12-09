import DleenCollatz.FlatCycles.AmplitudeOctaves
import DleenCollatz.FlatCycles.Oscillation32

/-! # The actual-cycle infinite amplitude tail, conditional on the exact Salikhov input -/
namespace Collatz.FlatCycles.OddCycle
open Tails RotationCount RotationArc
noncomputable section
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option exponentiation.threshold 1000000
variable {R : ℕ} [NeZero R]

/-- A logarithmic lower bound gives the reciprocal clock-defect estimate needed for spreads. -/
theorem reciprocal_defect_le_ratio (C : OddCycle R) :
    1/C.normalizedDefect ≤ Real.log 2*
      (((2 : ℕ)^C.period : ℝ)/((2^C.period-3^R : ℕ) : ℝ)) := by
  let p : ℝ := ((2 : ℕ)^C.period : ℝ)
  let t : ℝ := ((3 : ℕ)^R : ℝ)
  let D : ℝ := ((2^C.period-3^R : ℕ) : ℝ)
  have hp : 0 < p := by dsimp [p]; positivity
  have ht : 0 < t := by dsimp [t]; positivity
  have hD : 0 < D := by dsimp [D]; exact_mod_cast Nat.sub_pos_of_lt C.three_pow_lt_two_pow
  have hsum : D+t = p := by dsimp [D, t, p]; exact_mod_cast Nat.sub_add_cancel C.three_pow_lt_two_pow.le
  have hlog : Real.log (p/t) = C.normalizedDefect*Real.log 2 := by
    rw [Real.log_div hp.ne' ht.ne']
    dsimp [p, t]
    simp only [Real.log_pow]
    unfold normalizedDefect
    field_simp
  have hlow := Real.one_sub_inv_le_log_of_pos (div_pos hp ht)
  rw [hlog, inv_div] at hlow
  have hlow' : D ≤ C.normalizedDefect*Real.log 2*p := by
    have hh := (sub_le_iff_le_add).mp hlow
    have hm := mul_le_mul_of_nonneg_right hh hp.le
    field_simp at hm
    nlinarith only [hm, hsum]
  change 1/C.normalizedDefect ≤ Real.log 2*(p/D)
  apply (div_le_iff₀ C.normalizedDefect_pos).mpr
  rw [show Real.log 2*(p/D)*C.normalizedDefect =
      (Real.log 2*p*C.normalizedDefect)/D by ring]
  apply (le_div_iff₀ hD).mpr
  nlinarith only [hlow']

/-- The sharp `2^54 R^(39/7)` spread majorant, derived from the displayed arithmetic input. -/
theorem salikhov_amplitude_spread (C : OddCycle R) (H : EffectiveSalikhovInput)
    (hR : R ≠ 1) (hamp : C.amplitude ≤ 243/100) :
    (C.maxState : ℝ)-C.minState < (2 : ℝ)^54*(R : ℝ)^((39 : ℝ)/7) := by
  have hRp : (0 : ℝ) < R := Nat.cast_pos.mpr (NeZero.pos R)
  have hL : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hratio := H.ratio_bound (NeZero.pos R) C.three_pow_lt_two_pow
  have hrecip := C.reciprocal_defect_le_ratio.trans (mul_le_mul_of_nonneg_left hratio hL.le)
  have hspread := (C.amplitude_head_bounds hR hamp).2.2.2
  have hmul := mul_le_mul_of_nonneg_left hrecip (show 0 ≤ (143/207 : ℝ)*R by positivity)
  have hcoeff : (143/207 : ℝ)*Real.log 2*(2 : ℝ)^55 < (2 : ℝ)^54 := by
    nlinarith only [Real.log_two_lt_d9]
  have hpower : (R : ℝ)^((39 : ℝ)/7) = (R : ℝ)*(R : ℝ)^((32 : ℝ)/7) := by
    rw [show (39 : ℝ)/7 = 1+32/7 by norm_num, Real.rpow_add hRp, Real.rpow_one]
  have hmul₂ := mul_lt_mul_of_pos_right hcoeff
    (mul_pos hRp (Real.rpow_pos_of_pos hRp ((32 : ℝ)/7)))
  rw [hpower]
  simp only [div_eq_mul_inv] at hspread hmul
  nlinarith only [hspread, hmul, hmul₂]

private theorem window_lt_period {z : ℝ} (hz : 2380 ≤ z) {r : ℝ} (hr : 0 < r)
    (he : Real.log r = z*Real.log 2) : amplitudeWindow z < r := by
  have hL : (2/3 : ℝ) ≤ Real.log 2 := by linarith only [Real.log_two_gt_d9]
  have hz0 : 0 ≤ z := by linarith only [hz]
  have hexp := Real.add_one_le_exp (z*Real.log 2/2)
  have hbase : 1+z/3 ≤ Real.exp (z*Real.log 2/2) := by
    have hh := mul_le_mul_of_nonneg_left hL hz0
    linarith only [hexp, hh]
  have hsquare : (Real.exp (z*Real.log 2/2))^2 = r := by
    rw [pow_two, ← Real.exp_add, show z*Real.log 2/2+z*Real.log 2/2 = z*Real.log 2 by ring,
      ← he, Real.exp_log hr]
  have hquad : (1+z/3)^2 ≤ r := by
    have hh := mul_nonneg (sub_nonneg.mpr hbase)
      (show 0 ≤ Real.exp (z*Real.log 2/2)+(1+z/3) by positivity)
    nlinarith only [hh, hsquare]
  have hlinear : amplitudeWindow z < 4*z+40 := by unfold amplitudeWindow; linarith only [hz]
  have hgrowth : 4*z+40 < r := by
    have hh := mul_nonneg hz0 (show 0 ≤ z-2380 by linarith only [hz])
    nlinarith only [hquad, hh, hz]
  exact hlinear.trans hgrowth

private theorem tail_window_budget {ell : ℕ} (hell : 2380 ≤ ell) :
    AmplitudeOctaves.window (ell+34)*2^(AmplitudeOctaves.window (ell+34)) < 2^ell := by
  induction ell using Nat.strong_induction_on with
  | _ ell ih =>
    by_cases hbase : ell < 2383
    · have he : ell = 2380 ∨ ell = 2381 ∨ ell = 2382 := by omega
      rcases he with rfl | rfl | rfl <;> decide +kernel
    · let k := ell-3
      have hk : 2380 ≤ k := by dsimp [k]; omega
      have hi := ih k (by dsimp [k]; omega) hk
      let m := AmplitudeOctaves.window (k+34)
      have hm : 2 < m := by dsimp [m, AmplitudeOctaves.window]; omega
      have he : AmplitudeOctaves.window (ell+34) = m+2 := by
        dsimp [m, k, AmplitudeOctaves.window]
        omega
      have hpow : (2 : ℕ)^ell = 8*2^k := by
        rw [show ell = k+3 by dsimp [k]; omega, pow_add]
        norm_num
        ring
      rw [he, hpow, pow_add]
      norm_num
      change m*2^m < 2^k at hi
      have hp : 0 < (2 : ℕ)^m := by positivity
      have hstep := Nat.mul_lt_mul_of_pos_right (show m+2 < 2*m by omega) hp
      nlinarith only [hi, hstep]

private theorem log_period_ge (hlarge : 2^2380 ≤ R) :
    2380 ≤ logTwo R := by
  have hRp : (0 : ℝ) < R := Nat.cast_pos.mpr (NeZero.pos R)
  have hh : (2 : ℝ)^2380 ≤ R := by exact_mod_cast hlarge
  have hl := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ)^2380) hh
  rw [Real.log_pow] at hl
  apply (le_div_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mpr
  norm_num only [Nat.cast_ofNat] at hl
  exact hl

/-- The small-defect infinite tail, now on actual cycles and with all rounding accounted for. -/
theorem amplitude_tail_small_defect (C : OddCycle R) (H : EffectiveSalikhovInput)
    (hR : R ≠ 1) (hlarge : 2^2380 ≤ R) (hamp : C.amplitude ≤ 243/100)
    (hsmall : C.normalizedDefect ≤ 1/(2 : ℝ)^32) : False := by
  have hRp : (0 : ℝ) < R := Nat.cast_pos.mpr (NeZero.pos R)
  have hL : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hD := C.normalizedDefect_pos
  let z := logTwo (R : ℝ)
  have hz : 2380 ≤ z := log_period_ge hlarge
  have hzL : z*Real.log 2 = Real.log (R : ℝ) := by dsimp [z, logTwo]; field_simp
  let X : ℝ := (2 : ℝ)^54*(R : ℝ)^((39 : ℝ)/7)
  have hX : 0 < X := by dsimp [X]; positivity
  have hlogX : logTwo X = 54+(39/7)*z := by
    dsimp [X, z, logTwo]
    rw [Real.log_mul (by positivity) (Real.rpow_pos_of_pos hRp _).ne',
      Real.log_pow, Real.log_rpow hRp]
    norm_num only [Nat.cast_ofNat]
    field_simp
  have hlogXpos : 0 < logTwo X := by rw [hlogX]; linarith only [hz]
  let n : ℕ := ⌈logTwo X⌉₊
  have hn : logTwo X ≤ (n : ℝ) := Nat.le_ceil _
  have hnupper : (n : ℝ) ≤ (39/7)*z+55 := by
    have hh := (Nat.ceil_lt_add_one hlogXpos.le).le
    change (n : ℝ) ≤ logTwo X+1 at hh
    rw [hlogX] at hh
    linarith only [hh]
  have hXpow : X ≤ (2 : ℝ)^n := by
    apply Real.le_pow_of_log_le (by norm_num : (0 : ℝ) < 2)
    unfold logTwo at hn
    exact (div_le_iff₀ hL).mp hn
  have hspan := AmplitudeOctaves.span_of_real C
    ((C.salikhov_amplitude_spread H hR hamp).trans_le hXpow)
  let b : ℝ := 1054/665
  have hb : 0 < b := by norm_num [b]
  let m : ℕ := ⌊((n : ℝ)+1)/b⌋₊+1
  have hm : 0 < m := by dsimp [m]; omega
  have hmR : (0 : ℝ) < m := by positivity
  have hmfloor := Nat.floor_le (show 0 ≤ ((n : ℝ)+1)/b by positivity)
  have hmupper : (m : ℝ) ≤ amplitudeWindow z := by
    have he : (m : ℝ) = (⌊((n : ℝ)+1)/b⌋₊ : ℝ)+1 := by dsimp [m]; push_cast; rfl
    unfold amplitudeWindow
    dsimp [b] at hmfloor he
    linarith only [hmfloor, he, hnupper]
  have hbβ : b < Real.log 3/Real.log 2 := by
    have hh := Oscillation32.log_slope_bracket.1
    dsimp [b]
    linarith only [hh]
  have hbperiod : b*(R : ℝ) < C.period := by
    have hh := mul_lt_mul_of_pos_right hbβ hRp
    have hp : (R : ℝ)*(Real.log 3/Real.log 2) < C.period := sub_pos.mp C.normalizedDefect_pos
    exact hh.trans (by simpa only [mul_comm] using hp)
  have hmb : (n : ℝ)+1 < (m : ℝ)*b := by
    have hh : ((n : ℝ)+1)/b < (m : ℝ) := by
      simpa only [m, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (((n : ℝ)+1)/b)
    exact (div_lt_iff₀ hb).mp hh
  have hM : (n+1)*R ≤ m*C.period := by
    have h₁ := mul_lt_mul_of_pos_right hmb hRp
    have h₂ := mul_lt_mul_of_pos_left hbperiod hmR
    have hh : ((n : ℝ)+1)*R ≤ (m : ℝ)*C.period := by nlinarith only [h₁, h₂]
    exact_mod_cast hh
  have hmperiod : (m : ℝ) < R := hmupper.trans_lt
    (window_lt_period hz hRp hzL.symm)
  have h32 : (2 : ℝ)^32 ≤ R := by
    have hh : (2 : ℕ)^32 ≤ R :=
      (Nat.pow_le_pow_right (by decide) (by decide : 32 ≤ 2380)).trans hlarge
    exact_mod_cast hh
  let γ : ℝ := 51-32*(Real.log 3/Real.log 2)
  have hγ : 0 < γ ∧ γ < 703/2500 := by
    have hh := Oscillation32.log_slope_bracket
    dsimp [γ]
    constructor <;> linarith only [hh.1, hh.2]
  have hfract : Int.fract (-(32 : ℝ)*(Real.log 3/Real.log 2)) = γ := by
    have hf : ⌊-(32 : ℝ)*(Real.log 3/Real.log 2)⌋ = (-51 : ℤ) := by
      apply Int.floor_eq_iff.mpr
      norm_num only [Int.cast_neg, Int.cast_ofNat]
      have hh := Oscillation32.log_slope_bracket
      constructor <;> linarith only [hh.1, hh.2]
    rw [Int.fract, hf]
    dsimp [γ]
    norm_num
    ring
  let N : ℕ := ⌊(m : ℝ)*γ+3⌋₊
  have hN : maxVisits (Real.log 3/Real.log 2) m γ ≤ N := by
    apply (max_le_iff _ _ _ _).mpr
    intro x
    have hh := Oscillation32.left_arc_visits x m
    rw [hfract] at hh
    exact Nat.le_floor hh.le
  let u : ℝ := logTwo ((243/100)/2)+C.normalizedDefect+1/(R : ℝ)
  have hwidth : u+(m : ℝ)*C.normalizedDefect/R ≤ γ := by
    have hrecip := one_div_le_one_div_of_le (by positivity : (0 : ℝ) < (2 : ℝ)^32) h32
    have hmdiv : (m : ℝ)/R ≤ 1 := (div_le_one hRp).mpr hmperiod.le
    have hprod := mul_le_mul hmdiv hsmall hD.le (by norm_num : (0 : ℝ) ≤ 1)
    have hgap : (281/1000 : ℝ)+3/(2 : ℝ)^32 < γ := by
      have hh := Oscillation32.log_slope_bracket.2
      have hn : (281/1000 : ℝ)+3/(2 : ℝ)^32 < 51-32*(24727/15601 : ℝ) := by norm_num
      dsimp [γ]
      linarith only [hn, hh]
    dsimp [u]
    simp only [div_eq_mul_inv] at hprod hrecip ⊢
    nlinarith only [hprod, hrecip, hsmall, amplitude_eta_lt_tau, hgap]
  have hab : (C.period : ℝ)/R = Real.log 3/Real.log 2+C.normalizedDefect/R := by
    unfold normalizedDefect
    field_simp
    ring
  have hmove := moving_slope (J := m) (m := m) (NeZero.pos R) hD.le le_rfl hab le_rfl u
  have hvis := hmove.trans ((max_mono_width _ _ hwidth).trans hN)
  have hu1 : u ≤ 1 := by
    have hh : 0 ≤ (m : ℝ)*C.normalizedDefect/R := by positivity
    linarith only [hwidth, hh, hγ.2]
  have hcount := C.amplitude_prefix_of_visits hR hamp hm hM hspan le_rfl hu1 hvis
  have hcountR : (R : ℝ) ≤ (2*(m : ℝ))*(2 : ℝ)^N := by exact_mod_cast hcount
  have hlog := Real.log_le_log hRp hcountR
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog
  have hmLog : logTwo (2*(m : ℝ))*Real.log 2 = Real.log (2*(m : ℝ)) := by
    unfold logTwo
    field_simp
  have hlogbound : z ≤ logTwo (2*(m : ℝ))+N := by
    apply (mul_le_mul_iff_of_pos_right hL).mp
    nlinarith only [hlog, hzL, hmLog]
  have hNreal : (N : ℝ) ≤ (m : ℝ)*γ+3 := Nat.floor_le (add_nonneg (mul_nonneg hmR.le hγ.1.le) (by norm_num))
  have hcomp := mul_le_mul_of_nonneg_left hγ.2.le hmR.le
  have hpack : z ≤ logTwo (2*(m : ℝ))+(703/2500)*(m : ℝ)+3 := by
    nlinarith only [hlogbound, hNreal, hcomp]
  exact no_amplitude_tail_packing hz hmR hmupper hpack

/-- The whole closed infinite tail, with the exact all-height arithmetic input displayed. -/
theorem amplitude_infinite_tail (C : OddCycle R) (H : EffectiveSalikhovInput)
    (hR : R ≠ 1) (hlarge : 2^2380 ≤ R) : (243/100 : ℝ) < C.amplitude := by
  by_contra hn
  have hamp := le_of_not_gt hn
  by_cases hs : C.normalizedDefect ≤ 1/(2 : ℝ)^32
  · exact C.amplitude_tail_small_defect H hR hlarge hamp hs
  · have hDlarge : 1/(2 : ℝ)^32 < C.normalizedDefect := lt_of_not_ge hs
    let ell := Nat.log 2 R
    have hpowlo : 2^ell ≤ R := Nat.pow_log_le_self 2 (NeZero.ne R)
    have hpowhi : R < 2^(ell+1) := Nat.lt_pow_succ_log_self (by decide) R
    have hell : 2380 ≤ ell := (Nat.le_log_iff_pow_le (by decide) (NeZero.ne R)).mpr hlarge
    have hRp : (0 : ℝ) < R := Nat.cast_pos.mpr (NeZero.pos R)
    have hspan0 : (0 : ℝ) ≤ C.maxState-C.minState := by
      have hh : (C.minState : ℝ) ≤ C.maxState := by exact_mod_cast C.minState_le C.maxIndex
      linarith only [hh]
    have hspread := (C.amplitude_head_bounds hR hamp).2.2.2
    have hclear := (lt_div_iff₀ C.normalizedDefect_pos).mp hspread
    have hprod := mul_nonneg hspan0 (sub_nonneg.mpr hDlarge.le)
    have hbound : (C.maxState : ℝ)-C.minState < (2 : ℝ)^33*R := by
      norm_num at hprod ⊢
      nlinarith only [hclear, hprod, hRp]
    have hRhi : (R : ℝ) < (2 : ℝ)^(ell+1) := by exact_mod_cast hpowhi
    have hpow : (2 : ℝ)^(ell+34) = (2 : ℝ)^33*(2 : ℝ)^(ell+1) := by
      rw [show ell+34 = 33+(ell+1) by omega, pow_add]
    have hspan := AmplitudeOctaves.span_of_real C (n := ell+34) (by
      rw [hpow]
      nlinarith only [hbound, hRhi])
    have hcount := C.amplitude_unrestricted_prefix hR hamp (AmplitudeOctaves.window_clock C) hspan
    exact (not_lt_of_ge (hpowlo.trans hcount)) (tail_window_budget hell)

end
end Collatz.FlatCycles.OddCycle
