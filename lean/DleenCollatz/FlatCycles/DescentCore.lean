import Collatz.Corridor

/-! # Paper 20: first descent and the small-state cycle test -/

namespace Collatz.FlatCycles.Descent

/-- A directly reducible spelling of the shortcut map for finite certificates. -/
def fastStep (n : ℕ) : ℕ := if n % 2 = 0 then n/2 else (3*n+1)/2

theorem fastStep_eq (n : ℕ) : fastStep n = Collatz.shortcutStep n := by
  simp only [fastStep, Collatz.shortcutStep, Nat.even_iff]

theorem step_pos {n : ℕ} (hn : 0 < n) : 0 < fastStep n := by
  unfold fastStep
  split_ifs with h
  · have : 2 ≤ n := by omega
    omega
  · omega

/-- Stop at the first value below the initial state. -/
def descendsWithin (start : ℕ) : ℕ → ℕ → Bool
  | 0, x => decide (x < start)
  | fuel+1, x => if x < start then true else descendsWithin start fuel (fastStep x)

theorem descendsWithin_sound {start fuel x : ℕ} (hx : 0 < x)
    (h : descendsWithin start fuel x = true) :
    ∃ k ≤ fuel, 0 < fastStep^[k] x ∧ fastStep^[k] x < start := by
  induction fuel generalizing x with
  | zero =>
    exact ⟨0, le_rfl, hx, of_decide_eq_true h⟩
  | succ fuel ih =>
    by_cases hlt : x < start
    · exact ⟨0, by omega, hx, hlt⟩
    · have hh : descendsWithin start fuel (fastStep x) = true := by
        simpa [descendsWithin, hlt] using h
      obtain ⟨k, hk, hp, hs⟩ := ih (step_pos hx) hh
      exact ⟨k+1, by omega, by simpa only [Function.iterate_succ_apply] using hp,
        by simpa only [Function.iterate_succ_apply] using hs⟩


end Collatz.FlatCycles.Descent
