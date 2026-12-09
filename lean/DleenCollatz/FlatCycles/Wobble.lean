import DleenCollatz.FlatCycles.AmplitudePreparation

/-! # The global oscillation comparison and the exact height of a normalized profile -/

namespace Collatz.FlatCycles.OddCycle

open Tails
noncomputable section
variable {R : ℕ} [NeZero R]

private theorem discrepancy_extrema (C : OddCycle R) (i : ZMod R) :
    (∃ a, ∀ b, C.discrepancy i a ≤ C.discrepancy i b) ∧
      (∃ a, ∀ b, C.discrepancy i b ≤ C.discrepancy i a) := by
  constructor
  · obtain ⟨a, _, ha⟩ := Finset.univ.exists_min_image (C.discrepancy i) (by simp)
    exact ⟨a, fun b => ha b (by simp)⟩
  · obtain ⟨a, _, ha⟩ := Finset.univ.exists_max_image (C.discrepancy i) (by simp)
    exact ⟨a, fun b => ha b (by simp)⟩

def discrepancyMinIndex (C : OddCycle R) (i : ZMod R) : ZMod R :=
  Classical.choose (C.discrepancy_extrema i).1

def discrepancyMaxIndex (C : OddCycle R) (i : ZMod R) : ZMod R :=
  Classical.choose (C.discrepancy_extrema i).2

/-- The manuscript's `Φ`, with no assumption on the choice of origin. -/
def oscillation (C : OddCycle R) (i : ZMod R) : ℝ :=
  C.discrepancy i (C.discrepancyMaxIndex i)-C.discrepancy i (C.discrepancyMinIndex i)

theorem discrepancy_min_le (C : OddCycle R) (i a : ZMod R) :
    C.discrepancy i (C.discrepancyMinIndex i) ≤ C.discrepancy i a :=
  Classical.choose_spec (C.discrepancy_extrema i).1 a

theorem discrepancy_le_max (C : OddCycle R) (i a : ZMod R) :
    C.discrepancy i a ≤ C.discrepancy i (C.discrepancyMaxIndex i) :=
  Classical.choose_spec (C.discrepancy_extrema i).2 a

theorem discrepancy_sub_le_oscillation (C : OddCycle R) (i a b : ZMod R) :
    C.discrepancy i b-C.discrepancy i a ≤ C.oscillation i := by
  unfold oscillation
  linarith [C.discrepancy_min_le i a, C.discrepancy_le_max i b]

/-- The local arc estimate for an arbitrary ordered pair of columns. -/
theorem discrepancy_pair_bound (C : OddCycle R) (i a b : ZMod R) :
    |logTwo ((C.state (i+b) : ℝ)/C.state (i+a))-
      (C.discrepancy i b-C.discrepancy i a)| < C.normalizedDefect := by
  let t := (b-a).val
  have ht : t < R := (b-a).val_lt
  have he : ((a.val+t : ℕ) : ZMod R) = b := by
    push_cast
    simp only [ZMod.natCast_zmod_val, t]
    abel
  have hd := C.discrepancy_add i a.val t
  rw [he, ZMod.natCast_zmod_val] at hd
  have hb := C.discrepancy_arc_bound (i+a) ht
  rw [C.clock_full, C.clockDefect_eq_normalizedDefect] at hb
  have he' : i+a+(t : ZMod R) = i+b := by
    dsimp [t]
    rw [ZMod.natCast_zmod_val]
    abel
  rw [he', ← hd] at hb
  exact hb

theorem log_ratio_le_amplitude (C : OddCycle R) (a b : ZMod R) :
    logTwo ((C.state b : ℝ)/C.state a) ≤ logTwo C.amplitude := by
  have ha : (0 : ℝ) < C.state a := Nat.cast_pos.mpr (C.positive a)
  have hb : (0 : ℝ) < C.state b := Nat.cast_pos.mpr (C.positive b)
  have hA : 0 ≤ C.amplitude := le_trans (by norm_num) C.amplitude_ge_one
  have hh := C.pairwise_amplitude hA le_rfl b a
  exact div_le_div_of_nonneg_right
    (Real.log_le_log (div_pos hb ha) ((div_le_iff₀ ha).mpr hh))
    (Real.log_pos (by norm_num)).le

/-- Lemma `lem:wobble`: comparison of the two global extrema spans, strictly. -/
theorem amplitude_oscillation (C : OddCycle R) (i : ZMod R) :
    |logTwo C.amplitude-C.oscillation i| < C.normalizedDefect := by
  have h₁ := C.discrepancy_pair_bound i (C.minIndex-i) (C.maxIndex-i)
  have h₂ := C.discrepancy_pair_bound i (C.discrepancyMinIndex i) (C.discrepancyMaxIndex i)
  have he₁ : i+(C.minIndex-i) = C.minIndex := by abel
  have he₂ : i+(C.maxIndex-i) = C.maxIndex := by abel
  rw [he₁, he₂] at h₁
  change |logTwo C.amplitude-_| < _ at h₁
  change |_-C.oscillation i| < _ at h₂
  have hup := C.discrepancy_sub_le_oscillation i (C.minIndex-i) (C.maxIndex-i)
  have hlo := C.log_ratio_le_amplitude (i+C.discrepancyMinIndex i) (i+C.discrepancyMaxIndex i)
  exact abs_lt.mpr ⟨by linarith [(abs_lt.mp h₂).1], by linarith [(abs_lt.mp h₁).2]⟩

theorem FloorProfile.discrepancy_floor {C : OddCycle R} {i : ZMod R}
    (P : C.FloorProfile i) (t : ℕ) :
    ⌊C.discrepancy i t⌋ = (P.defect t : ℤ) := by
  rw [C.discrepancy_natCast, P.discrepancy_decomposition]
  simp

theorem FloorProfile.minimum_zero {C : OddCycle R} {i : ZMod R}
    (P : C.FloorProfile i) : C.discrepancy i (C.discrepancyMinIndex i) = 0 := by
  have hlo := P.nonnegative (C.discrepancyMinIndex i).val
  have hhi := C.discrepancy_min_le i 0
  change 0 ≤ C.discrepancy i (C.discrepancyMinIndex i) at hlo
  have hzero : C.discrepancy i 0 = 0 := by simp [discrepancy, clock]
  rw [hzero] at hhi
  exact le_antisymm hhi hlo

/-- Lemma `lem:wobble`: the maximum defect is exactly `⌊Φ⌋`, attained in one period. -/
theorem FloorProfile.maximum_height {C : OddCycle R} {i : ZMod R}
    (P : C.FloorProfile i) :
    ∃ t < R, (P.defect t : ℤ) = ⌊C.oscillation i⌋ ∧
      ∀ u < R, P.defect u ≤ P.defect t := by
  refine ⟨(C.discrepancyMaxIndex i).val, (C.discrepancyMaxIndex i).val_lt, ?_, ?_⟩
  · rw [oscillation, P.minimum_zero, sub_zero, ← P.discrepancy_floor]
    simp only [ZMod.natCast_zmod_val]
  · intro u _
    have hh := Int.floor_mono (C.discrepancy_le_max i (u : ZMod R))
    rw [P.discrepancy_floor, ← ZMod.natCast_zmod_val (C.discrepancyMaxIndex i),
      P.discrepancy_floor] at hh
    exact_mod_cast hh

end
end Collatz.FlatCycles.OddCycle
