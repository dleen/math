import DleenCollatz.FlatCycles.AmplitudeBounds
import DleenCollatz.FlatCycles.BreakBudget
import DleenCollatz.FlatCycles.ContinuedFractionData

/-! # A sound finite checker for the individual-period amplitude cover -/
namespace Collatz.FlatCycles.FiniteAmplitude
open scoped BigOperators
open OddCycle ContinuedFractionData

def scale : ℕ := 2^128
def betaLo : ℕ := 539334791226324661741812949289599217105
def betaHi : ℕ := 539334791226324661741812949289599217106

theorem beta_enclosed :
    (betaLo : ℝ)/scale ≤ Real.log 3/Real.log 2 ∧
      Real.log 3/Real.log 2 ≤ (betaHi : ℝ)/scale := by
  have hl : (betaLo : ℚ)/scale ≤ betaLower := by
    norm_num [betaLo, scale, betaLower, logTwoFloor, logThreeHalvesFloor]
  have hu : betaUpper ≤ (betaHi : ℚ)/scale := by
    norm_num [betaHi, scale, betaUpper, logTwoFloor, logThreeHalvesFloor]
  have hlR : (betaLo : ℝ)/scale ≤ (betaLower : ℝ) := by
    have hh := (Rat.cast_le (K := ℝ)).mpr hl
    push_cast at hh
    exact hh
  have huR : (betaUpper : ℝ) ≤ (betaHi : ℝ)/scale := by
    have hh := (Rat.cast_le (K := ℝ)).mpr hu
    push_cast at hh
    exact hh
  exact ⟨hlR.trans beta_enclosure.1, beta_enclosure.2.trans huR⟩

def clock (r : ℕ) : ℕ := (r*betaHi+scale-1)/scale
def deltaLo (r : ℕ) : ℚ := clock r-(r : ℚ)*betaHi/scale
def deltaHi (r : ℕ) : ℚ := clock r-(r : ℚ)*betaLo/scale

def prefixLength (r : ℕ) : ℕ := Nat.log2 ⌈(143/207 : ℚ)*r/deltaLo r⌉₊+1
def window (r : ℕ) : ℕ := ((prefixLength r+1)*r+clock r-1)/clock r
def width (r : ℕ) : ℕ := min r ⌈(r : ℚ)*(281/1000+deltaHi r)⌉₊

/-- The two direct head tests, followed by the exact distinct-break-key budget. -/
def Accepted (r : ℕ) : Prop :=
  0 < clock r ∧ ((clock r-1 : ℕ) : ℚ) < (r : ℚ)*betaLo/scale ∧
    0 < deltaLo r ∧
    (min ((143/207 : ℚ)*r/(3*(r-2 : ℚ))) ((r : ℚ)*(100/69)/(3*399327)) ≤ deltaLo r ∨
     (0 < window r ∧ width r ≤ r ∧
       (143/207 : ℚ)*r ≤ 2^(prefixLength r)*deltaLo r ∧
       (prefixLength r+1)*r ≤ window r*clock r ∧
       (r : ℚ)*(281/1000+deltaHi r) ≤ width r ∧
       PhaseEncoding.breakBudget (clock r) r (window r) (width r) < r))

instance (r : ℕ) : Decidable (Accepted r) := by unfold Accepted; infer_instance

/-- The arithmetic checker consumes only explicit integer/rational premises. -/
theorem excludes_one {R : ℕ} [NeZero R] (C : OddCycle R) (hR : R ≠ 1)
    (hamp : C.amplitude ≤ 243/100) (hA : Accepted R) : False := by
  have hb := C.amplitude_head_bounds hR hamp
  have hD := C.normalizedDefect_pos
  have hRp : (0 : ℝ) < R := Nat.cast_pos.mpr (NeZero.pos R)
  have hβ := beta_enclosed
  have hscale : (0 : ℝ) < scale := by norm_num [scale]
  have hleft : ((clock R-1 : ℕ) : ℝ) < (R : ℝ)*betaLo/scale := by
    have hh := (Rat.cast_lt (K := ℝ)).mpr hA.2.1
    push_cast at hh
    exact hh
  have hkpos := hA.1
  have hclock : C.period = clock R := by
    simp only [div_eq_mul_inv] at hleft
    have hL : ((clock R-1 : ℕ) : ℝ) < C.period := by
      have hmul := mul_le_mul_of_nonneg_left hβ.1 hRp.le
      unfold normalizedDefect at hD
      simp only [div_eq_mul_inv] at hmul hD
      nlinarith only [hleft, hmul, hD]
    have hloN : clock R ≤ C.period := by
      have hh : clock R-1 < C.period := by exact_mod_cast hL
      omega
    have hdlo : (0 : ℝ) < (clock R : ℝ)-(R : ℝ)*betaHi/scale := by
      have hh := (Rat.cast_lt (K := ℝ)).mpr hA.2.2.1
      push_cast [deltaLo] at hh
      exact hh
    have hU : (C.period : ℝ) < (clock R : ℝ)+1 := by
      have hmul := mul_le_mul_of_nonneg_left hβ.2 hRp.le
      unfold normalizedDefect at hb
      simp only [div_eq_mul_inv] at hmul hdlo hb
      nlinarith only [hmul, hb.1, hdlo]
    have hhiN : C.period < clock R+1 := by exact_mod_cast hU
    omega
  have hlo : (deltaLo R : ℝ) ≤ C.normalizedDefect := by
    have hh := mul_le_mul_of_nonneg_left hβ.2 hRp.le
    unfold deltaLo normalizedDefect
    push_cast
    rw [hclock]
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh]
  have hhi : C.normalizedDefect ≤ (deltaHi R : ℝ) := by
    have hh := mul_le_mul_of_nonneg_left hβ.1 hRp.le
    unfold deltaHi normalizedDefect
    push_cast
    rw [hclock]
    simp only [div_eq_mul_inv] at hh ⊢
    linarith only [hh]
  rcases hA.2.2.2 with hhead | hbudget
  · have hheadR : min ((143/207 : ℝ)*R/(3*((R : ℝ)-2)))
        ((R : ℝ)*(100/69)/(3*399327)) ≤ (deltaLo R : ℝ) := by
      have hh := (Rat.cast_le (K := ℝ)).mpr hhead
      push_cast at hh
      exact hh
    exact (lt_min hb.2.1 hb.2.2.1).not_ge (hheadR.trans hlo)
  · have hsize : (143/207 : ℝ)*R ≤ (2 : ℝ)^(prefixLength R)*(deltaLo R : ℝ) := by
      have hh := (Rat.cast_le (K := ℝ)).mpr hbudget.2.2.1
      push_cast at hh
      exact hh
    have hspan : C.maxState-C.minState < 2^(prefixLength R) := by
      have hspread := hb.2.2.2
      have hcleared := (lt_div_iff₀ hD).mp hspread
      have hmono := mul_le_mul_of_nonneg_left hlo (show 0 ≤ (2 : ℝ)^(prefixLength R) by positivity)
      have hh : (C.maxState : ℝ)-C.minState < (2 : ℝ)^(prefixLength R) := by
        exact (mul_lt_mul_iff_of_pos_right hD).mp (hcleared.trans_le (hsize.trans hmono))
      have hsub : ((C.maxState-C.minState : ℕ) : ℝ) = (C.maxState : ℝ)-C.minState :=
        Nat.cast_sub (show C.minState ≤ C.maxState from C.minState_le C.maxIndex)
      rw [← hsub] at hh
      exact_mod_cast hh
    have hS : (R : ℝ)*(Tails.logTwo ((243/100)/2)+C.normalizedDefect) ≤ width R := by
      have hh : (R : ℝ)*(281/1000+(deltaHi R : ℝ)) ≤ width R := by
        have hc := (Rat.cast_le (K := ℝ)).mpr hbudget.2.2.2.2.1
        push_cast at hc
        exact hc
      have hm := mul_le_mul_of_nonneg_left (add_le_add amplitude_eta_lt_tau.le hhi) hRp.le
      exact hm.trans hh
    apply C.exclude_amplitude_packet hR hamp (n := prefixLength R) (M := window R) (S := width R)
      (by simpa only [hclock] using hbudget.2.2.2.1) hS hspan
    have hbb := PhaseEncoding.budget_le_breakBudget (K := clock R) (S := width R)
      (NeZero.pos R) hbudget.1 hbudget.2.1
    simpa only [hclock] using hbb.trans_lt hbudget.2.2.2.2.2

def checkRange : ℕ → ℕ → Bool
  | _, 0 => true
  | r, n+1 => decide (Accepted r) && checkRange (r+1) n

theorem checkRange_sound (a n : ℕ) (hs : checkRange a n = true) :
    ∀ R, a ≤ R → R < a+n → Accepted R := by
  induction n generalizing a with
  | zero => intro R h₁ h₂; omega
  | succ n ih =>
    have hh : decide (Accepted a) = true ∧ checkRange (a+1) n = true := by
      simpa only [checkRange, Bool.and_eq_true] using hs
    intro R h₁ h₂
    by_cases he : R = a
    · exact he ▸ of_decide_eq_true hh.1
    · exact ih (a+1) hh.2 R (by omega) (by omega)

end Collatz.FlatCycles.FiniteAmplitude
