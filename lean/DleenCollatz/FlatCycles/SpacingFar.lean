import DleenCollatz.FlatCycles.AmplitudePreparation
import DleenCollatz.FlatCycles.CycleCounts

/-! # Paper 20: the complete far-level spacing-seven exclusion -/

namespace Collatz.FlatCycles.Spacing

/-- A convenient slightly wider far-level window, using the slope lower bound `3/2`. -/
def farWindow (ell : ℕ) : ℕ := 2*(ell+4)/3+1

/-- The octave counting inequality on every far level, starting at the exact base case. -/
theorem far_budget {ell : ℕ} (hell : 6 ≤ ell) : farWindow ell*fG 7 (farWindow ell) < 2^ell := by
  induction ell using Nat.strong_induction_on with
  | _ ell ih =>
    by_cases he : ell = 6
    · subst ell
      norm_num [farWindow, fG_of_le (show 7 ≤ 7 by decide)]
    · let k := ell-1
      have hk : 6 ≤ k := by dsimp [k]; omega
      have hi := ih k (by dsimp [k]; omega) hk
      let m := farWindow k
      have hm : 7 ≤ m := by dsimp [m, farWindow]; omega
      have hn : farWindow ell ≤ m+1 := by dsimp [m, k, farWindow]; omega
      have hmono := fG_monotone 7 hn
      have hc := Nat.mul_le_mul hn hmono
      have hg := seven_growth hm
      have hgp := Nat.mul_le_mul_left (m+1) hg
      have hf : 0 < fG 7 m := by
        have hh := fG_monotone 7 (Nat.zero_le m)
        rw [fG_zero] at hh
        omega
      have hpos := Nat.mul_pos (show 0 < 2*m-4 by omega) hf
      have hstrict : (m+1)*fG 7 (m+1) < 2*(m*fG 7 m) := by nlinarith
      have heq : (2 : ℕ)^ell = 2*2^k := by rw [show ell = k+1 by dsimp [k]; omega, pow_succ]; ring
      rw [heq]
      change m*fG 7 m < 2^k at hi
      nlinarith

end Collatz.FlatCycles.Spacing

namespace Collatz.FlatCycles.OddCycle

noncomputable section

variable {R : ℕ} [NeZero R]

/-- The elementary global slope lower bound used in the far branch. -/
theorem three_odd_lt_two_period (C : OddCycle R) : 3*R < 2*C.period := by
  have hD := C.defect_pos
  have hRpos : (0 : ℝ) < R := Nat.cast_pos.mpr (NeZero.pos R)
  have hL : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have hlog : (3/2 : ℝ)*Real.log 2 < Real.log 3 := by
    nlinarith [Real.log_two_lt_d9, Real.log_three_gt_d9]
  have hmul := mul_pos hRpos (sub_pos.mpr hlog)
  have hgoal : (3 : ℝ)*R < 2*C.period := by
    by_contra h
    have hh := mul_nonneg (show 0 ≤ (3 : ℝ)*R-2*C.period by linarith) hL.le
    nlinarith
  exact_mod_cast hgoal

/-- Every state of a height-one actual cycle has the same cleared numerator bound. -/
theorem FloorProfile.state_size {C : OddCycle R} {i : ZMod R}
    (P : C.FloorProfile i) (hd : ∀ t, P.defect t ≤ 1) (a : ZMod R) :
    3*(2^C.period-3^R)*C.state a < 4*R*2^C.period := by
  have hs := C.height_one_size a (fun j _ => by
    rw [C.clock_full]
    have hh := P.translated_clock_bound hd (a-i).val j
    simpa only [ZMod.natCast_zmod_val, add_sub_cancel] using hh)
  simpa only [C.clock_full] using hs

/-- Section 5: all far levels are excluded at once, with the manuscript's cyclic
separation convention and no Diophantine hypothesis. -/
theorem spacing_seven_far (C : OddCycle R) {i : ZMod R} {d : ZMod R → ℕ}
    (h0 : d 0 = 0) (hd : ∀ s, d s ≤ 1)
    (hp : ∀ s < R, C.clock i s+d s = s*C.period/R)
    (hsep : Spacing.CyclicSeparated 7 d) (hfar : 2*3^R ≤ 2^C.period) : R = 1 := by
  have hfinite : C.HeightOneProfile i := by
    refine ⟨d, h0, hd, ?_⟩
    intro s hs
    simpa only [C.clock_full] using hp s hs
  by_cases hsmall : R ≤ 306
  · exact C.small_height_one_trivial hsmall i hfinite
  have hRlarge : 307 ≤ R := by omega
  obtain ⟨P, hP⟩ := C.floorProfile_of_heightOne hfinite
  let ell := Nat.log 2 R
  have hpowlo : 2^ell ≤ R := Nat.pow_log_le_self 2 (NeZero.ne R)
  have hpowhi : R < 2^(ell+1) := Nat.lt_pow_succ_log_self (by decide) R
  have hell : 6 ≤ ell := (Nat.le_log_iff_pow_le (by decide) (NeZero.ne R)).mpr (by omega)
  let n := ell+3
  let M := Spacing.farWindow ell
  have hD : 0 < 2^C.period-3^R := Nat.sub_pos_of_lt C.three_pow_lt_two_pow
  have hpd : 2^C.period ≤ 2*(2^C.period-3^R) := by omega
  have hstates (a : ZMod R) : C.state a < 2^n := by
    have hs := P.state_size hP a
    have hm := Nat.mul_le_mul_left (4*R) hpd
    have hc : 3*C.state a < 8*R := Nat.lt_of_mul_lt_mul_right (show
        (3*C.state a)*(2^C.period-3^R) < (8*R)*(2^C.period-3^R) by nlinarith)
    have he1 : (2 : ℕ)^(ell+1) = 2*2^ell := by rw [pow_succ]; ring
    have he3 : (2 : ℕ)^n = 8*2^ell := by dsimp [n]; rw [pow_add]; norm_num; ring
    rw [he1] at hpowhi
    rw [he3]
    nlinarith
  have hspan : C.maxState-C.minState < 2^n :=
    (Nat.sub_le _ _).trans_lt (hstates C.maxIndex)
  have hMr : 2*(ell+4) < 3*M := by dsimp [M, Spacing.farWindow]; omega
  have hslope := C.three_odd_lt_two_period
  have hmul1 := Nat.mul_lt_mul_of_pos_right hMr C.period_pos
  have hmul2 := Nat.mul_lt_mul_of_pos_left hslope (show 0 < ell+4 by omega)
  have hM : (n+1)*R ≤ M*C.period := by dsimp [n]; nlinarith
  have hcount := C.cyclic_double_step_bound (G := 7) (by decide) (by omega) h0 hd hp hsep hM
    (fun j => ⟨C.minState_le j, C.le_maxState j⟩) hspan
  have hupper := Nat.mul_le_mul_left M (min_le_left (Spacing.fG 7 M)
    (Spacing.fG ((7-1)*(C.period-R)/R+1) ((M-1)*(C.period-R)/R+2)))
  have hbudget := Spacing.far_budget hell
  change M*Spacing.fG 7 M < 2^ell at hbudget
  omega

end
end Collatz.FlatCycles.OddCycle
