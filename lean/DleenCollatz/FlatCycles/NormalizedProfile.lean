import DleenCollatz.FlatCycles.Clocks
import DleenCollatz.FlatCycles.LogSlope

/-! # Paper 20: amplitude localization of an actual normalized floor profile -/

namespace Collatz.FlatCycles.OddCycle

open Tails

noncomputable section

variable {R : ℕ} [NeZero R]

/-- Integer defects of a floor-normalized actual clock, for every number of odd steps. -/
structure FloorProfile (C : OddCycle R) (i : ZMod R) where
  defect : ℕ → ℕ
  zero : defect 0 = 0
  equation : ∀ t, C.clock i t+defect t = t*C.period/R
  periodic : ∀ t, defect (t+R) = defect t

theorem exists_FloorProfile (C : OddCycle R) : ∃ i, Nonempty (C.FloorProfile i) := by
  obtain ⟨i, d, h0, he, hp⟩ := C.exists_floor_profile
  exact ⟨i, ⟨d, h0, he, hp⟩⟩

private theorem floor_slope (K R t : ℕ) :
    ⌊((t : ℝ)*(K : ℝ)/(R : ℝ))⌋ = ((t*K/R : ℕ) : ℤ) := by
  rw [show (t : ℝ)*(K : ℝ)/(R : ℝ) = ((t*K : ℕ) : ℝ)/(R : ℝ) by push_cast; rfl,
    Int.floor_div_natCast, Int.floor_natCast, Int.natCast_ediv]

/-- The exact `fract+d` decomposition of every normalized column. -/
theorem FloorProfile.discrepancy_decomposition {C : OddCycle R} {i : ZMod R}
    (P : C.FloorProfile i) (t : ℕ) :
    (t : ℝ)*(C.period : ℝ)/R-C.clock i t =
      Int.fract ((t : ℝ)*(C.period : ℝ)/R)+P.defect t := by
  have he : (C.clock i t : ℝ)+(P.defect t : ℝ) = ((t*C.period/R : ℕ) : ℝ) := by
    exact_mod_cast P.equation t
  rw [Int.fract, floor_slope, Int.cast_natCast]
  linarith

theorem FloorProfile.nonnegative {C : OddCycle R} {i : ZMod R}
    (P : C.FloorProfile i) (t : ℕ) :
    0 ≤ (t : ℝ)*(C.period : ℝ)/R-C.clock i t := by
  rw [P.discrepancy_decomposition]
  exact add_nonneg (Int.fract_nonneg _) (Nat.cast_nonneg _)

/-- An amplitude bound controls every recentered column, uniformly through period wraps. -/
theorem discrepancy_lt_of_amplitude (C : OddCycle R) {A : ℝ} (_hA : 0 < A)
    (hamp : ∀ a b, (C.state a : ℝ) ≤ A*C.state b) (i : ZMod R) (t : ℕ) :
    (t : ℝ)*(C.period : ℝ)/R-C.clock i t < logTwo A+C.normalizedDefect := by
  let j := t%R
  have hj : j < R := Nat.mod_lt _ (NeZero.pos R)
  have hb := C.discrepancy_arc_bound i hj
  rw [C.clock_full, C.clockDefect_eq_normalizedDefect] at hb
  have hxi : (0 : ℝ) < C.state i := Nat.cast_pos.mpr (C.positive i)
  have hxj : (0 : ℝ) < C.state (i+j) := Nat.cast_pos.mpr (C.positive _)
  have hratio : (C.state (i+j) : ℝ)/C.state i ≤ A := (div_le_iff₀ hxi).mpr (hamp _ _)
  have hlog : logTwo ((C.state (i+j) : ℝ)/C.state i) ≤ logTwo A :=
    div_le_div_of_nonneg_right (Real.log_le_log (div_pos hxj hxi) hratio)
      (Real.log_pos (by norm_num)).le
  have he : (t : ℝ)*(C.period : ℝ)/R-C.clock i t =
      (j : ℝ)*(C.period : ℝ)/R-C.clock i j := by
    rw [← C.discrepancy_natCast, ← C.discrepancy_natCast]
    congr 1
    dsimp [j]
    simp
  rw [he]
  linarith [(abs_lt.mp hb).1]

/-- If `log₂ A+Δ<2`, the canonical profile has height at most one. -/
theorem FloorProfile.height_one {C : OddCycle R} {i : ZMod R} (P : C.FloorProfile i)
    {A : ℝ} (hA : 0 < A) (hamp : ∀ a b, (C.state a : ℝ) ≤ A*C.state b)
    (hheight : logTwo A+C.normalizedDefect < 2) : ∀ t, P.defect t ≤ 1 := by
  intro t
  have hu := C.discrepancy_lt_of_amplitude hA hamp i t
  rw [P.discrepancy_decomposition] at hu
  have hn := Int.fract_nonneg ((t : ℝ)*(C.period : ℝ)/R)
  have hh : (P.defect t : ℝ) < 2 := by linarith
  have hhN : P.defect t < 2 := by exact_mod_cast hh
  omega

/-- A unit defect is confined to the manuscript's short phase arc. -/
theorem FloorProfile.phase_localization {C : OddCycle R} {i : ZMod R}
    (P : C.FloorProfile i) {A : ℝ} (hA : 0 < A)
    (hamp : ∀ a b, (C.state a : ℝ) ≤ A*C.state b) {t : ℕ} (ht : P.defect t = 1) :
    Int.fract ((t : ℝ)*(C.period : ℝ)/R) < logTwo (A/2)+C.normalizedDefect := by
  have hu := C.discrepancy_lt_of_amplitude hA hamp i t
  rw [P.discrepancy_decomposition, ht, Nat.cast_one] at hu
  have he : logTwo (A/2) = logTwo A-1 := by
    unfold logTwo
    rw [Real.log_div hA.ne' (by norm_num)]
    field_simp
  linarith

/-- The same arc localization in exact integer residue coordinates. -/
theorem FloorProfile.phase_residue {C : OddCycle R} {i : ZMod R}
    (P : C.FloorProfile i) {s : ℝ} {S : ℕ}
    (hphase : ∀ t, P.defect t = 1 → Int.fract ((t : ℝ)*(C.period : ℝ)/R) < s)
    (hS : (R : ℝ)*s ≤ S) {t : ℕ} (ht : P.defect t = 1) : t*C.period%R < S := by
  have hh := hphase t ht
  have hRp : (0 : ℝ) < R := Nat.cast_pos.mpr (NeZero.pos R)
  have hdiv : ((t*C.period%R : ℕ) : ℝ) =
      ((t : ℝ)*(C.period : ℝ)/R-((t*C.period/R : ℕ) : ℝ))*R := by
    have he := Nat.div_add_mod (t*C.period) R
    have heR : (R : ℝ)*((t*C.period/R : ℕ) : ℝ)+((t*C.period%R : ℕ) : ℝ) =
        (t : ℝ)*C.period := by exact_mod_cast he
    field_simp
    nlinarith
  rw [Int.fract, floor_slope] at hh
  rw [Int.cast_natCast] at hh
  have hm := (mul_lt_mul_of_pos_right hh hRp).trans_le (show s*(R : ℝ) ≤ S by nlinarith)
  rw [← hdiv] at hm
  exact_mod_cast hm

/-- The global clock profile supplies the finite periodic profile used by small-cycle assembly. -/
theorem FloorProfile.toHeightOneProfile {C : OddCycle R} {i : ZMod R}
    (P : C.FloorProfile i) (hheight : ∀ t, P.defect t ≤ 1) : C.HeightOneProfile i := by
  refine ⟨fun j => P.defect j.val, ?_, fun j => hheight _, ?_⟩
  · simpa only [ZMod.val_zero] using P.zero
  · intro t ht
    have he := P.equation t
    change C.clock i t+P.defect ((t : ZMod R).val) = t*C.clock i R/R
    rw [ZMod.val_natCast_of_lt ht, C.clock_full]
    exact he

end
end Collatz.FlatCycles.OddCycle
