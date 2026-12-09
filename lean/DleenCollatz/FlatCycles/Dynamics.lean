import DleenCollatz.FlatCycles.Cycle

/-! # Paper 20: reconstructing shortcut dynamics from odd gap equations -/

namespace Collatz.FlatCycles

open Function
open scoped BigOperators

/-- A block of `k` halving steps on an exact power of two. -/
theorem shortcut_halve_pow (y k : ℕ) : Collatz.shortcutStep^[k] (2^k*y) = y := by
  induction k with
  | zero => simp
  | succ k ih =>
    have he : Even (2^(k+1)*y) := ⟨2^k*y, by ring⟩
    rw [iterate_succ_apply, Collatz.shortcutStep_of_even he]
    have hh : 2^(k+1)*y = 2*(2^k*y) := by ring
    rw [hh, Nat.mul_div_cancel_left _ (by decide)]
    exact ih

/-- An odd gap equation is an actual shortcut segment, including all its halvings. -/
theorem gap_realizes_shortcut {x y g : ℕ} (hx : Odd x) (hg : 0 < g)
    (he : 2^g*y = 3*x+1) : Collatz.shortcutStep^[g] x = y := by
  obtain ⟨k, rfl⟩ : ∃ k, g = k+1 := ⟨g-1, by omega⟩
  have hs : Collatz.shortcutStep x = 2^k*y := by
    rw [Collatz.shortcutStep_of_odd hx, ← he,
      show 2^(k+1)*y = 2*(2^k*y) by ring, Nat.mul_div_cancel_left _ (by decide)]
  rw [iterate_succ_apply, hs, shortcut_halve_pow]

namespace OddCycle

variable {R : ℕ} [NeZero R]

theorem shortcut_segment (C : OddCycle R) (i : ZMod R) :
    Collatz.shortcutStep^[C.gap i] (C.state i) = C.state (i+1) :=
  gap_realizes_shortcut (C.odd i) (C.gap_pos i) (C.equation i)

/-- Cumulative shortcut clock, based at an arbitrary odd state. -/
def clock (C : OddCycle R) (i : ZMod R) : ℕ → ℕ
  | 0 => 0
  | t+1 => C.gap (i+t) + clock C i t

/-- The exact cycle-to-dynamics adapter for every partial odd traversal. -/
theorem clock_iterate (C : OddCycle R) (i : ZMod R) (t : ℕ) :
    Collatz.shortcutStep^[C.clock i t] (C.state i) = C.state (i+t) := by
  induction t with
  | zero => simp [clock]
  | succ t ih =>
    rw [clock, iterate_add_apply, ih, C.shortcut_segment]
    congr 1
    push_cast
    abel

theorem clock_pos (C : OddCycle R) (i : ZMod R) {t : ℕ} (ht : 0 < t) :
    0 < C.clock i t := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k+1 := ⟨t-1, by omega⟩
  exact Nat.add_pos_left (C.gap_pos _) _

/-- Every state described by the odd equations lies on an actual positive shortcut cycle. -/
theorem periodic_state (C : OddCycle R) (i : ZMod R) :
    ∃ K > 0, Collatz.shortcutStep^[K] (C.state i) = C.state i := by
  refine ⟨C.clock i R, C.clock_pos i (NeZero.pos R), ?_⟩
  simpa using C.clock_iterate i R

/-- A cycle with one odd state is the trivial positive cycle. -/
theorem period_one (C : OddCycle 1) (i : ZMod 1) : C.state i = 1 := by
  have he := C.equation i
  have hs : i+1 = i := Subsingleton.elim _ _
  rw [hs] at he
  have hx := C.positive i
  have hg := C.gap_pos i
  by_cases hg2 : C.gap i ≤ 1
  · have hh : C.gap i = 1 := by omega
    rw [hh] at he
    norm_num at he
    omega
  · have hpow : 4 ≤ 2^C.gap i := by
      exact (show 4 = 2^2 by norm_num).le.trans (Nat.pow_le_pow_right (by decide) (by omega))
    have hmul := Nat.mul_le_mul_right (C.state i) hpow
    omega

end OddCycle

/-- Iterating the trivial shortcut cycle never leaves `{1,2}`. -/
theorem shortcut_iterate_one_le_two (t : ℕ) : Collatz.shortcutStep^[t] 1 ≤ 2 := by
  have hm (k : ℕ) : Collatz.shortcutStep^[k] 1 = 1 ∨ Collatz.shortcutStep^[k] 1 = 2 := by
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [iterate_succ_apply']
      rcases ih with h | h
      · rw [h]
        exact Or.inr (by decide)
      · rw [h]
        exact Or.inl (by decide)
  rcases hm t with h | h <;> omega

/-- A positive periodic point which reaches one belongs to the trivial cycle. -/
theorem periodic_of_reaches_one {x K : ℕ} (hK : 0 < K)
    (hp : Collatz.shortcutStep^[K] x = x) (hr : ∃ t, Collatz.shortcutStep^[t] x = 1) : x ≤ 2 := by
  obtain ⟨t, ht⟩ := hr
  have hmul : t ≤ t*K := by nlinarith
  have hper : IsPeriodicPt Collatz.shortcutStep K x := hp
  have hcycle : Collatz.shortcutStep^[t*K] x = x := hper.const_mul t
  have hh : Collatz.shortcutStep^[t*K-t] 1 = x := by
    rw [← ht, ← iterate_add_apply, Nat.sub_add_cancel hmul]
    exact hcycle
  rw [← hh]
  exact shortcut_iterate_one_le_two _

end Collatz.FlatCycles
