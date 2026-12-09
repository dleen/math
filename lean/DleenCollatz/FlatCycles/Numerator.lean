import DleenCollatz.FlatCycles.Dynamics

/-! # Paper 20: the cycle numerator, including its actual-dynamics adapter -/

namespace Collatz.FlatCycles

open scoped BigOperators

/-- The usual positive cycle numerator (`eq:numerator`). -/
def cycleNumerator (P : ℕ → ℕ) (t : ℕ) : ℕ :=
  ∑ j ∈ Finset.range t, 3^(t-1-j)*2^(P j)

theorem cycleNumerator_succ (P : ℕ → ℕ) (t : ℕ) :
    cycleNumerator P (t+1) = 3*cycleNumerator P t+2^(P t) := by
  unfold cycleNumerator
  rw [Finset.sum_range_succ, Finset.mul_sum]
  simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]
  congr 1
  apply Finset.sum_congr rfl
  intro j hj
  have hjt := Finset.mem_range.mp hj
  have he : t-j = (t-1-j)+1 := by omega
  rw [he, pow_succ]
  ring

/-- Affine iteration of the odd gap equations, for every finite prefix. -/
theorem affine_gap_iteration (P g x : ℕ → ℕ) (hP0 : P 0 = 0)
    (hP : ∀ t, P (t+1) = P t+g t)
    (hx : ∀ t, 2^(g t)*x (t+1) = 3*x t+1) (t : ℕ) :
    2^(P t)*x t = 3^t*x 0+cycleNumerator P t := by
  induction t with
  | zero => simp [hP0, cycleNumerator]
  | succ t ih =>
    rw [hP, pow_add, mul_assoc, hx, mul_add, mul_one,
      ← mul_assoc, mul_comm (2^(P t)) 3, mul_assoc, ih, cycleNumerator_succ, pow_succ]
    ring

theorem cycleNumerator_pos {P : ℕ → ℕ} {t : ℕ} (ht : 0 < t) : 0 < cycleNumerator P t := by
  unfold cycleNumerator
  apply Finset.sum_pos'
  · intro _ _
    omega
  · exact ⟨0, Finset.mem_range.mpr ht, Nat.mul_pos (by positivity) (by positivity)⟩

namespace OddCycle

variable {R : ℕ} [NeZero R]

/-- The exact affine identity along the actual odd-state clock. -/
theorem affine_clock (C : OddCycle R) (i : ZMod R) (t : ℕ) :
    2^(C.clock i t)*C.state (i+t) =
      3^t*C.state i+cycleNumerator (C.clock i) t := by
  have hh := affine_gap_iteration (C.clock i) (fun j => C.gap (i+j))
    (fun j => C.state (i+j)) rfl (fun j => by simp only [clock]; omega)
    (fun j => by
      have he := C.equation (i+j)
      simpa only [Nat.cast_add, Nat.cast_one, add_assoc] using he) t
  simpa only [Nat.cast_zero, add_zero] using hh

/-- Paper 20 `eq:numerator`, at every choice of odd origin. -/
theorem numerator_identity (C : OddCycle R) (i : ZMod R) :
    (2^(C.clock i R)-3^R)*C.state i = cycleNumerator (C.clock i) R := by
  have hh := C.affine_clock i R
  simp only [ZMod.natCast_self, add_zero] at hh
  rw [Nat.sub_mul, hh, Nat.add_sub_cancel_left]

/-- Strict positivity of the denominator in the clock formulation. -/
theorem clock_denominator_pos (C : OddCycle R) (i : ZMod R) : 3^R < 2^(C.clock i R) := by
  have hh := C.affine_clock i R
  simp only [ZMod.natCast_self, add_zero] at hh
  have hp := cycleNumerator_pos (P := C.clock i) (NeZero.pos R)
  have hx := C.positive i
  nlinarith

end OddCycle
end Collatz.FlatCycles
