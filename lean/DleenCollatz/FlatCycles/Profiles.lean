import DleenCollatz.FlatCycles.Numerator
import DleenCollatz.FlatCycles.Tails

/-! # Paper 20: exact discrepancy and the local oscillation bound -/

namespace Collatz.FlatCycles

open scoped BigOperators
open Tails

noncomputable section

namespace OddCycle

variable {R : ℕ} [NeZero R]

/-- The local additive correction `h_i = log₂(1+1/(3x_i))`. -/
def correction (C : OddCycle R) (i : ZMod R) : ℝ :=
  Real.log (1+1/(3*(C.state i : ℝ))) / Real.log 2

/-- Sum of corrections over a forward arc of `t` odd transitions. -/
def arcCorrection (C : OddCycle R) (i : ZMod R) (t : ℕ) : ℝ :=
  ∑ j ∈ Finset.range t, C.correction (i+j)

/-- Positive logarithmic defect, in the clock based at `i`. -/
def clockDefect (C : OddCycle R) (i : ZMod R) : ℝ :=
  (C.clock i R : ℝ)-R*(Real.log 3/Real.log 2)

theorem correction_pos (C : OddCycle R) (i : ZMod R) : 0 < C.correction i := by
  have hx : (0 : ℝ) < C.state i := Nat.cast_pos.mpr (C.positive i)
  apply div_pos ?_ (Real.log_pos (by norm_num))
  apply Real.log_pos
  have hp : (0 : ℝ) < 1/(3*(C.state i : ℝ)) := by positivity
  linarith

/-- Telescoping the individual logarithmic gap equations. -/
theorem log_clock_arc (C : OddCycle R) (i : ZMod R) (t : ℕ) :
    (C.clock i t : ℝ)*Real.log 2+Real.log (C.state (i+t)) =
      (t : ℝ)*Real.log 3+Real.log (C.state i)+C.arcCorrection i t*Real.log 2 := by
  have hL : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  induction t with
  | zero => simp [clock, arcCorrection]
  | succ t ih =>
    have hgap := C.log_gap (i+t)
    have hcorr : C.correction (i+t)*Real.log 2 =
        Real.log (1+1/(3*(C.state (i+t) : ℝ))) := by
      unfold correction
      field_simp
    have harc : C.arcCorrection i (t+1) = C.arcCorrection i t+C.correction (i+t) :=
      Finset.sum_range_succ _ _
    have hx : i+((t+1 : ℕ) : ZMod R) = (i+t)+1 := by push_cast; abel
    rw [clock, Nat.cast_add, harc, hx, Nat.cast_add, Nat.cast_one]
    nlinarith

/-- `eq:product`, now in the actual cumulative clock used by the profile. -/
theorem arcCorrection_full (C : OddCycle R) (i : ZMod R) :
    C.arcCorrection i R = C.clockDefect i := by
  have hh := C.log_clock_arc i R
  simp only [ZMod.natCast_self, add_zero] at hh
  have hL : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  unfold clockDefect
  field_simp
  nlinarith

theorem arcCorrection_bounds (C : OddCycle R) (i : ZMod R) {t : ℕ} (ht : t < R) :
    0 ≤ C.arcCorrection i t ∧ C.arcCorrection i t < C.clockDefect i := by
  constructor
  · exact Finset.sum_nonneg fun j _ => (C.correction_pos (i+j)).le
  · rw [← C.arcCorrection_full i]
    exact Finset.sum_lt_sum_of_subset (Finset.range_mono ht.le)
      (Finset.mem_range.mpr ht) (by simp) (C.correction_pos (i+t))
      (fun j _ _ => (C.correction_pos (i+j)).le)

theorem clockDefect_pos (C : OddCycle R) (i : ZMod R) : 0 < C.clockDefect i := by
  have hh := (C.arcCorrection_bounds i (t := 0) (NeZero.pos R)).2
  simpa [arcCorrection] using hh

/-- The exact arc identity in the proof of Lemma `lem:wobble`. -/
theorem discrepancy_arc_identity (C : OddCycle R) (i : ZMod R) (t : ℕ) :
    logTwo ((C.state (i+t) : ℝ)/C.state i) -
      ((t : ℝ)*(C.clock i R : ℝ)/R-C.clock i t) =
      C.arcCorrection i t-(t : ℝ)*C.clockDefect i/R := by
  have hh := C.log_clock_arc i t
  have hx : (0 : ℝ) < C.state i := Nat.cast_pos.mpr (C.positive i)
  have hy : (0 : ℝ) < C.state (i+t) := Nat.cast_pos.mpr (C.positive _)
  have hL : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hR : (R : ℝ) ≠ 0 := by exact_mod_cast (NeZero.ne R)
  unfold logTwo clockDefect
  rw [Real.log_div hy.ne' hx.ne']
  field_simp
  nlinarith

/-- Lemma `lem:wobble`: the strict local discrepancy estimate, at every origin. -/
theorem discrepancy_arc_bound (C : OddCycle R) (i : ZMod R) {t : ℕ} (ht : t < R) :
    |logTwo ((C.state (i+t) : ℝ)/C.state i) -
      ((t : ℝ)*(C.clock i R : ℝ)/R-C.clock i t)| < C.clockDefect i := by
  rw [C.discrepancy_arc_identity]
  have hb := C.arcCorrection_bounds i ht
  have hD := C.clockDefect_pos i
  have hRp : (0 : ℝ) < R := Nat.cast_pos.mpr (NeZero.pos R)
  have htR : (t : ℝ) < R := by exact_mod_cast ht
  have hlo : (0 : ℝ) ≤ (t : ℝ)*C.clockDefect i/R := by positivity
  have hhi : (t : ℝ)*C.clockDefect i/R < C.clockDefect i := by
    apply (div_lt_iff₀ hRp).mpr
    nlinarith
  exact abs_lt.mpr ⟨by linarith, by linarith⟩

end OddCycle

/-- The normalized integer lift formula `eq:lift`, from nonnegative discrepancies. -/
theorem normalized_lift {a : ℝ} {P : ℤ} (he : 0 ≤ a-P) :
    ∃ d : ℕ, a-P = Int.fract a+d ∧ P = ⌊a⌋-(d : ℤ) := by
  have hd : (0 : ℤ) ≤ ⌊a⌋-P := by
    have hh : 0 ≤ ⌊a-(P : ℝ)⌋ := Int.floor_nonneg.mpr he
    simpa only [Int.floor_sub_intCast] using hh
  refine ⟨(⌊a⌋-P).toNat, ?_, ?_⟩
  · have hh : (((⌊a⌋-P).toNat : ℕ) : ℤ) = ⌊a⌋-P := Int.toNat_of_nonneg hd
    have hhR : (((⌊a⌋-P).toNat : ℕ) : ℝ) = (⌊a⌋ : ℝ)-P := by exact_mod_cast hh
    rw [hhR, Int.fract]
    ring
  · rw [Int.toNat_of_nonneg hd]
    omega

end
end Collatz.FlatCycles
