import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.NormNum

/-! # The three-gap surplus certificate

The exponent index is excess over the all-ones clock. The depth-zero indicator
enforces that a further block can be appended at the terminal carry.
-/

namespace Langlands.SyracuseMeasureBook

/-- Number of `k` admissible gaps with total clock `k+d` starting at `b`.
Peeling a gap of size `i+1` spends `i` units of the excess budget. -/
def admissibleCount : ℕ → ℕ → ℕ → ℕ
  | 0, b, d => if b % 3 ≠ 0 ∧ d = 0 then 1 else 0
  | k+1, b, d => ((List.range (d+1)).map fun i =>
      let y := 2^(i+1) * b
      if y % 3 = 1 then admissibleCount k (y / 3) (d-i) else 0).sum

/-- Clear the common denominator `4^24` in the three-gap row. -/
def threeGapRow (b : ℕ) : ℕ :=
  ((List.range 21).map fun i =>
    let d := i+4
    admissibleCount 3 b d * 3^d * 4^(24-d)).sum

set_option maxRecDepth 10000 in
set_option maxHeartbeats 5000000 in
theorem mod81_three_gap_certificate :
    (∀ b : Fin 81, b.val % 3 ≠ 0 → 333499058914194 ≤ threeGapRow b.val) ∧
    threeGapRow 79 = 333499058914194 ∧ 7 * 4^24 < 6 * (333499058914194 : ℕ) := by
  decide +kernel

/-- A depth-`k` continuation with a unit terminal carry depends only on the
first `k+1` ternary digits. Division removes one digit at each inverse step. -/
theorem admissibleCount_congr {k b c : ℕ} (h : b ≡ c [MOD 3^(k+1)]) (d : ℕ) :
    admissibleCount k b d = admissibleCount k c d := by
  induction k generalizing b c d with
  | zero =>
    have h₀ : b % 3 = c % 3 := h
    simp [admissibleCount, h₀]
  | succ k ih =>
    simp only [admissibleCount]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    have hm := h.mul_left (2^(i+1))
    have h₃ := hm.of_dvd (dvd_pow_self 3 (Nat.succ_ne_zero _ : k+1+1 ≠ 0))
    change _ % 3 = _ % 3 at h₃
    rw [h₃]
    split
    · apply ih
      change _ / 3 % _ = _ / 3 % _
      simp only [← Nat.mod_mul_left_div_self, ← pow_succ]
      exact congrArg (· / 3) hm
    · rfl

theorem threeGapRow_lower {b : ℕ} (hb : b % 3 ≠ 0) : 333499058914194 ≤ threeGapRow b := by
  have h : b % 81 ≡ b [MOD 3^(3+1)] := Nat.mod_mod _ _
  have he : threeGapRow (b % 81) = threeGapRow b := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    dsimp only
    rw [admissibleCount_congr h]
  rw [← he]
  exact mod81_three_gap_certificate.1 ⟨b % 81, Nat.mod_lt _ (by decide)⟩
    (by simpa only [Nat.mod_mod_of_dvd _ (by decide : 3 ∣ 81)] using hb)

end Langlands.SyracuseMeasureBook
