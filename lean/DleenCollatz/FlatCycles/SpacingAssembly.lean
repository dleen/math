import DleenCollatz.FlatCycles.FiniteSpacingCertificates
import DleenCollatz.FlatCycles.SpacingMiddleCover

/-! # Paper 20: unconditional finite spacing and the all-period assembly -/

namespace Collatz.FlatCycles

namespace OddCycle

noncomputable section

variable {R : ℕ} [NeZero R]

/-- The spacing-seven theorem through every odd period up to 65536, unconditionally. -/
theorem spacing_seven_small (C : OddCycle R) {i : ZMod R} {d : ZMod R → ℕ}
    (h0 : d 0 = 0) (hd : ∀ j, d j ≤ 1)
    (hp : ∀ j < R, C.clock i j+d j = j*C.period/R)
    (hsep : Spacing.CyclicSeparated 7 d) (hHi : R ≤ 65536) : R = 1 := by
  have hfinite : C.HeightOneProfile i := by
    refine ⟨d, h0, hd, ?_⟩
    intro j hj
    simpa only [C.clock_full] using hp j hj
  by_cases hsmall : R ≤ 306
  · exact C.small_height_one_trivial hsmall i hfinite
  by_cases hfar : 2*3^R ≤ 2^C.period
  · exact C.spacing_seven_far h0 hd hp hsep hfar
  · exact False.elim (FiniteSpacing.near_spacing_excluded C (by omega) hHi h0 hd hp hsep (lt_of_not_ge hfar))

/-- All actual-cycle deductions for the middle range, consuming only the displayed
integer-arithmetic covering obligation. -/
theorem spacing_middle_excluded (C : OddCycle R) (F : MiddleSpacingCover)
    {i : ZMod R} {d : ZMod R → ℕ} (h0 : d 0 = 0) (hd : ∀ j, d j ≤ 1)
    (hp : ∀ j < R, C.clock i j+d j = j*C.period/R)
    (hsep : Spacing.CyclicSeparated 7 d) (hLo : 65537 ≤ R) (hHi : R < 2^20088)
    (hnear : 2^C.period < 2*3^R) : False := by
  obtain ⟨n, M, hsize, hM, hbudget⟩ := F.valid R C.period hLo hHi C.period_ge_odd
    C.period_le_twice C.three_pow_lt_two_pow hnear
  have hfinite : C.HeightOneProfile i := by
    refine ⟨d, h0, hd, ?_⟩
    intro j hj
    simpa only [C.clock_full] using hp j hj
  obtain ⟨P, hP⟩ := C.floorProfile_of_heightOne hfinite
  have hstates (a : ZMod R) : C.state a < 2^n := by
    have hs := P.state_size hP a
    have hh : (3*(2^C.period-3^R))*C.state a < (3*(2^C.period-3^R))*2^n := by
      nlinarith only [hs, hsize]
    exact Nat.lt_of_mul_lt_mul_left hh
  have hspan : C.maxState-C.minState < 2^n := (Nat.sub_le _ _).trans_lt (hstates C.maxIndex)
  have hc := C.cyclic_double_step_bound (G := 7) (by decide) (by omega) h0 hd hp hsep hM
    (fun j => ⟨C.minState_le j, C.le_maxState j⟩) hspan
  simp only [Spacing.fGc_eq] at hbudget
  norm_num only at hc hbudget
  omega

private theorem spacing_seven_below_of_middle_cover (C : OddCycle R) (F : MiddleSpacingCover)
    {i : ZMod R} {d : ZMod R → ℕ} (h0 : d 0 = 0) (hd : ∀ j, d j ≤ 1)
    (hp : ∀ j < R, C.clock i j+d j = j*C.period/R)
    (hsep : Spacing.CyclicSeparated 7 d) (hHi : R < 2^20088) : R = 1 := by
  by_cases hsmall : R ≤ 65536
  · exact C.spacing_seven_small h0 hd hp hsep hsmall
  by_cases hfar : 2*3^R ≤ 2^C.period
  · exact C.spacing_seven_far h0 hd hp hsep hfar
  · exact False.elim (C.spacing_middle_excluded F h0 hd hp hsep (by omega) hHi (lt_of_not_ge hfar))

/-- The spacing-seven theorem at every odd period below `2^20088`. -/
theorem spacing_seven_lt_two_pow_20088 (C : OddCycle R) {i : ZMod R} {d : ZMod R → ℕ}
    (h0 : d 0 = 0) (hd : ∀ j, d j ≤ 1)
    (hp : ∀ j < R, C.clock i j+d j = j*C.period/R)
    (hsep : Spacing.CyclicSeparated 7 d) (hHi : R < 2^20088) : R = 1 :=
  C.spacing_seven_below_of_middle_cover middleSpacingCover h0 hd hp hsep hHi

/-- The full spacing theorem from an explicit finite cover and the Salikhov input. -/
theorem spacing_seven_of_middle_cover (C : OddCycle R) (H : EffectiveSalikhovInput)
    (F : MiddleSpacingCover) {i : ZMod R} {d : ZMod R → ℕ}
    (h0 : d 0 = 0) (hd : ∀ j, d j ≤ 1)
    (hp : ∀ j < R, C.clock i j+d j = j*C.period/R)
    (hsep : Spacing.CyclicSeparated 7 d) : R = 1 := by
  by_cases hlarge : 2^20088 ≤ R
  · exact False.elim (C.spacing_seven_large H h0 hd hp hsep hlarge)
  · exact C.spacing_seven_below_of_middle_cover F h0 hd hp hsep (lt_of_not_ge hlarge)

/-- Paper 20, Theorem `thm:spacing`, conditional only on the Salikhov input. -/
theorem spacing_seven_of_effectiveSalikhov (C : OddCycle R) (H : EffectiveSalikhovInput)
    {i : ZMod R} {d : ZMod R → ℕ} (h0 : d 0 = 0) (hd : ∀ j, d j ≤ 1)
    (hp : ∀ j < R, C.clock i j+d j = j*C.period/R)
    (hsep : Spacing.CyclicSeparated 7 d) : R = 1 :=
  C.spacing_seven_of_middle_cover H middleSpacingCover h0 hd hp hsep

end
end OddCycle
end Collatz.FlatCycles
