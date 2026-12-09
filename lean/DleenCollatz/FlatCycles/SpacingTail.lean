import DleenCollatz.FlatCycles.SpacingFar

/-! # Paper 20: actual-cycle exclusion on the infinite spacing-seven tail -/

namespace Collatz.FlatCycles.Spacing

open Tails

noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 25000

/-- The characteristic-root estimate in logarithmic form, at every length. -/
theorem log_four_majorant (t : ℕ) : logTwo (fG 4 t : ℝ) ≤ 1+(15/32)*(t : ℝ) := by
  have hf : 0 < fG 4 t := by
    have hh := fG_monotone 4 (Nat.zero_le t)
    rw [fG_zero] at hh
    omega
  have hL : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hn : (fG 4 t : ℝ)*(500 : ℝ)^t ≤ 2*(691 : ℝ)^t := by exact_mod_cast four_majorant t
  have hh := Real.log_le_log (show (0 : ℝ) < (fG 4 t : ℝ)*(500 : ℝ)^t by positivity) hn
  rw [Real.log_mul (by positivity) (by positivity), Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_pow] at hh
  have hroot : (691 : ℝ)^32 ≤ 2^15*(500 : ℝ)^32 := by norm_num
  have hr := Real.log_le_log (by positivity : (0 : ℝ) < (691 : ℝ)^32) hroot
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow] at hr
  norm_num only [Nat.cast_ofNat] at hr
  have hp := mul_nonneg (Nat.cast_nonneg (α := ℝ) t)
    (show 0 ≤ (15/32)*Real.log 2-(Real.log 691-Real.log 500) by linarith)
  unfold logTwo
  apply (div_le_iff₀ hL).mpr
  nlinarith

/-- The manuscript's tail margin has more than 3800 spare binary bits. -/
theorem tail_margin {n : ℝ} (hn : 111979 ≤ n) :
    (39/7)*(logTwo (2*spacingWindow n)+(15/32)*spacingRanks n) < n-3857 := by
  have hl := spacing_log_envelope hn
  have hs : (0 : ℝ) < 1-(39/7)*((15/32)*(317/200-1)+(3/2)/spacingWindow 111979)/(1054/665) := by
    norm_num [spacingWindow]
  have hp := mul_nonneg (show 0 ≤ n-111979 by linarith) hs.le
  unfold spacingWindow at hl hp
  norm_num at hl hp
  unfold spacingRanks spacingWindow
  linarith

/-- A coarse linear bound is smaller than the entire dyadic octave from index ten. -/
theorem linear_lt_pow {ell : ℕ} (hell : 10 ≤ ell) : 6*ell+66 < 2^ell := by
  induction ell using Nat.strong_induction_on with
  | _ ell ih =>
    by_cases he : ell = 10
    · subst ell; decide
    · have hk : 10 ≤ ell-1 := by omega
      have hh := ih (ell-1) (by omega) hk
      have hp : (2 : ℕ)^ell = 2*2^(ell-1) := by
        calc
          2^ell = 2^((ell-1)+1) := by congr 1; omega
          _ = _ := by rw [pow_succ]; ring
      rw [hp]
      omega

/-- Integer tail parameters. The generous analytic margin absorbs the octave rounding. -/
def tailPrefix (ell : ℕ) : ℕ := 39*ell/7+64

def tailWindow (n : ℕ) : ℕ := (n+1)*665/1054+1

theorem tail_count_lt_octave {ell m L : ℕ} (hell : 20088 ≤ ell)
    (hm : 0 < m) (hM : (m : ℝ) ≤ spacingWindow (tailPrefix ell))
    (hLen : (L : ℝ) ≤ spacingRanks (tailPrefix ell)) : m*fG 4 L < 2^ell := by
  have hn : (111979 : ℝ) ≤ tailPrefix ell := by
    have hh : 111979 ≤ tailPrefix ell := by unfold tailPrefix; omega
    exact_mod_cast hh
  have hmargin := tail_margin hn
  have hf := log_four_majorant L
  have hfpos : 0 < fG 4 L := by
    have hh := fG_monotone 4 (Nat.zero_le L)
    rw [fG_zero] at hh
    omega
  have hmR : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have hL2 : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlogm : logTwo (m : ℝ) ≤ logTwo (spacingWindow (tailPrefix ell)) :=
    div_le_div_of_nonneg_right (Real.log_le_log hmR hM) hL2.le
  have hlogs : logTwo ((m*fG 4 L : ℕ) : ℝ) ≤
      logTwo (2*spacingWindow (tailPrefix ell))+(15/32)*spacingRanks (tailPrefix ell) := by
    have hWin : 0 < spacingWindow (tailPrefix ell : ℝ) := hmR.trans_le hM
    unfold logTwo at *
    rw [Nat.cast_mul, Real.log_mul hmR.ne' (Nat.cast_pos.mpr hfpos).ne',
      Real.log_mul (by norm_num) hWin.ne']
    have hm' := Real.log_le_log hmR hM
    have hf' := (div_le_iff₀ hL2).mp hf
    apply (div_le_iff₀ hL2).mpr
    rw [add_mul, div_mul_cancel₀ _ hL2.ne']
    have hlen := mul_nonneg (sub_nonneg.mpr hLen) hL2.le
    nlinarith
  have hnupper : (tailPrefix ell : ℝ) ≤ (39/7)*(ell : ℝ)+64 := by
    have hh := Nat.div_mul_le_self (39*ell) 7
    have hhR : (((39*ell/7 : ℕ) : ℝ))*7 ≤ 39*(ell : ℝ) := by exact_mod_cast hh
    unfold tailPrefix
    rw [Nat.cast_add, Nat.cast_ofNat]
    nlinarith only [hhR]
  have hlog : logTwo ((m*fG 4 L : ℕ) : ℝ) < ell := by nlinarith
  by_contra h
  have hpow : (2 : ℝ)^ell ≤ ((m*fG 4 L : ℕ) : ℝ) := by exact_mod_cast (le_of_not_gt h)
  have hh := Real.log_le_log (by positivity : (0 : ℝ) < (2 : ℝ)^ell) hpow
  rw [Real.log_pow] at hh
  have hlog' := (div_lt_iff₀ hL2).mp hlog
  nlinarith

end
end Collatz.FlatCycles.Spacing

namespace Collatz.FlatCycles.OddCycle

open Tails

noncomputable section

set_option maxHeartbeats 2000000
set_option maxRecDepth 100000
set_option exponentiation.threshold 25000

variable {R : ℕ} [NeZero R]

/-- The tighter rational lower slope in the actual-cycle window estimates. -/
theorem rational_slope_lower (C : OddCycle R) : 1054*R < 665*C.period := by
  have hD := C.defect_pos
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr (NeZero.pos R)
  have hL : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog : (1054/665 : ℝ)*Real.log 2 < Real.log 3 := by
    nlinarith [Real.log_two_lt_d9, Real.log_three_gt_d9]
  have hm := mul_pos hRpos (sub_pos.mpr hlog)
  have hgoal : (1054 : ℝ)*R < 665*C.period := by
    by_contra h
    have hh := mul_nonneg (show 0 ≤ (1054 : ℝ)*R-665*C.period by linarith) hL.le
    nlinarith
  exact_mod_cast hgoal

/-- Near levels have the required upper slope, with the exact one-step excess. -/
theorem near_slope_upper (C : OddCycle R) (hnear : 2^C.period < 2*3^R) :
    (C.period : ℝ) < (317/200)*(R : ℝ)+1 := by
  have hh : (2 : ℝ)^C.period < 2*(3 : ℝ)^R := by exact_mod_cast hnear
  have hl := Real.log_lt_log (by positivity : (0 : ℝ) < (2 : ℝ)^C.period) hh
  rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow] at hl
  have hL : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog : Real.log 3 < (317/200 : ℝ)*Real.log 2 := by
    nlinarith [Real.log_two_gt_d9, Real.log_three_lt_d9]
  have hp := mul_pos (Nat.cast_pos.mpr (NeZero.pos R) : (0 : ℝ) < R) (sub_pos.mpr hlog)
  by_contra h
  have hn := mul_nonneg (show 0 ≤ (C.period : ℝ)-((317/200)*R+1) by linarith) hL.le
  nlinarith

/-- Section 5's infinite near-level tail, on actual cycles and the explicit Salikhov input. -/
theorem spacing_seven_large (C : OddCycle R) (H : EffectiveSalikhovInput)
    {i : ZMod R} {d : ZMod R → ℕ} (h0 : d 0 = 0) (hd : ∀ s, d s ≤ 1)
    (hp : ∀ s < R, C.clock i s+d s = s*C.period/R)
    (hsep : Spacing.CyclicSeparated 7 d) (hlarge : 2^20088 ≤ R) : False := by
  by_cases hfar : 2*3^R ≤ 2^C.period
  · have hh := C.spacing_seven_far h0 hd hp hsep hfar
    have htwo : 2 ≤ (2 : ℕ)^20088 := (show 2 ≤ 2^1 by decide).trans
      (Nat.pow_le_pow_right (by decide) (by decide : 1 ≤ 20088))
    omega
  have hnear : 2^C.period < 2*3^R := lt_of_not_ge hfar
  have hfinite : C.HeightOneProfile i := by
    refine ⟨d, h0, hd, ?_⟩
    intro s hs
    simpa only [C.clock_full] using hp s hs
  obtain ⟨P, hP⟩ := C.floorProfile_of_heightOne hfinite
  let ell := Nat.log 2 R
  let n := Spacing.tailPrefix ell
  let M := Spacing.tailWindow n
  let L := (M-1)*(C.period-R)/R+2
  have hell : 20088 ≤ ell := (Nat.le_log_iff_pow_le (by decide) (NeZero.ne R)).mpr hlarge
  have hpowlo : 2^ell ≤ R := Nat.pow_log_le_self 2 (NeZero.ne R)
  have hpowhi : R < 2^(ell+1) := Nat.lt_pow_succ_log_self (by decide) R
  have hMpos : 0 < M := by dsimp [M, Spacing.tailWindow]; omega
  have hMcoarse : M ≤ 6*ell+66 := by dsimp [M, n, Spacing.tailWindow, Spacing.tailPrefix]; omega
  have hMR : M < R := hMcoarse.trans_lt ((Spacing.linear_lt_pow (by omega)).trans_le hpowlo)
  have hstates (a : ZMod R) : C.state a < 2^n := by
    have hs := P.salikhov_state_size hP H a
    have hr := Nat.pow_le_pow_left hpowhi.le 39
    have hmul := Nat.mul_le_mul_left (2^(57*7)) hr
    have he : 2^(57*7)*(2^(ell+1))^39 = (2 : ℕ)^(399+(ell+1)*39) := by
      rw [← pow_mul, ← pow_add]
    rw [he] at hmul
    have hExp : 399+(ell+1)*39 ≤ n*7 := by dsimp [n, Spacing.tailPrefix]; omega
    have hpw := Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) hExp
    have hh : (C.state a)^7 < (2^n)^7 :=
      (Nat.pow_le_pow_left (show C.state a ≤ 3*C.state a by omega) 7).trans_lt
        ((hs.trans_le hmul).trans_le (by simpa only [pow_mul] using hpw))
    exact (Nat.pow_lt_pow_iff_left (by decide)).mp hh
  have hspan : C.maxState-C.minState < 2^n := (Nat.sub_le _ _).trans_lt (hstates C.maxIndex)
  have hw : 665*(n+1) < 1054*M := by dsimp [M, Spacing.tailWindow]; omega
  have hslope := C.rational_slope_lower
  have h1 := Nat.mul_lt_mul_of_pos_right hw C.period_pos
  have h2 := Nat.mul_lt_mul_of_pos_left hslope (show 0 < n+1 by omega)
  have hM : (n+1)*R ≤ M*C.period := by nlinarith only [h1, h2]
  have hMreal : (M : ℝ) ≤ spacingWindow n := by
    have hh := Nat.div_mul_le_self ((n+1)*665) 1054
    unfold spacingWindow
    dsimp [M, Spacing.tailWindow]
    push_cast
    have hhR : (((n+1)*665/1054 : ℕ) : ℝ)*1054 ≤ ((n : ℝ)+1)*665 := by exact_mod_cast hh
    nlinarith only [hhR]
  have hSlopeU := C.near_slope_upper hnear
  have hKR := C.period_ge_odd
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr (NeZero.pos R)
  have hMminus : ((M-1 : ℕ) : ℝ) = (M : ℝ)-1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hMM : (M : ℝ)-1 < R := by
    have hh : ((M-1 : ℕ) : ℝ) < R := by exact_mod_cast (show M-1 < R by omega)
    rwa [hMminus] at hh
  have hLen : (L : ℝ) ≤ spacingRanks n := by
    have hq := Nat.div_mul_le_self ((M-1)*(C.period-R)) R
    have hqR : (((M-1)*(C.period-R)/R : ℕ) : ℝ)*(R : ℝ) ≤
        ((M : ℝ)-1)*((C.period : ℝ)-R) := by
      have ht : (((M-1)*(C.period-R)/R : ℕ) : ℝ)*(R : ℝ) ≤
          ((M-1 : ℕ) : ℝ)*((C.period-R : ℕ) : ℝ) := by exact_mod_cast hq
      simpa only [hMminus, Nat.cast_sub hKR] using ht
    have hMone : (1 : ℝ) ≤ M := by exact_mod_cast hMpos
    have hmul := mul_nonneg (sub_nonneg.mpr hMone)
      (show 0 ≤ (317/200)*(R : ℝ)+1-C.period by linarith)
    have hA : (((M-1)*(C.period-R)/R : ℕ) : ℝ) < ((M : ℝ)-1)*(317/200-1)+1 := by nlinarith only [hqR, hmul, hMM, hRpos]
    unfold spacingRanks
    change (((((M-1)*(C.period-R)/R : ℕ)+2 : ℕ)) : ℝ) ≤ _
    rw [Nat.cast_add, Nat.cast_ofNat]
    nlinarith only [hA, hMreal]
  have hG : 4 ≤ (7-1)*(C.period-R)/R+1 := by
    have hs := C.three_odd_lt_two_period
    have hdif := Nat.sub_add_cancel hKR
    have hh : 3*R ≤ 6*(C.period-R) := by nlinarith only [hs, hdif]
    have hdiv := (Nat.le_div_iff_mul_le (NeZero.pos R)).mpr hh
    norm_num at hdiv ⊢
    omega
  have hRG : 7 ≤ R := by omega
  have hc := C.cyclic_double_step_bound (n := n) (M := M) (by decide : 2 ≤ 7) hRG h0 hd hp hsep hM
    (fun j => ⟨C.minState_le j, C.le_maxState j⟩) hspan
  have hf := Spacing.fG_antitone_gap hG L
  have hmin := min_le_right (Spacing.fG 7 M)
    (Spacing.fG ((7-1)*(C.period-R)/R+1) L)
  have hcount : R ≤ M*Spacing.fG 4 L := hc.trans (Nat.mul_le_mul_left M (hmin.trans hf))
  have hbudget := Spacing.tail_count_lt_octave hell hMpos hMreal hLen
  omega

end
end Collatz.FlatCycles.OddCycle
