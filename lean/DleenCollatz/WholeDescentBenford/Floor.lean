import DleenCollatz.WholeDescentBenford.Orbit

/-! # Paper 23, Proposition 1.6: the ternary log-floor identity -/

namespace Collatz.WholeDescentBenford

open Finset

/-- Having leading ternary digit one, characterized by the containing power-of-three shell. -/
def LeadingTernaryOne (n : ℕ) : Prop := n < 2 * 3 ^ Nat.log 3 n

instance (n : ℕ) : Decidable (LeadingTernaryOne n) :=
  inferInstanceAs (Decidable (n < 2 * 3 ^ Nat.log 3 n))

noncomputable def logFloor (n : ℕ) : ℤ := ⌊Real.logb 3 (n : ℝ)⌋

theorem logFloor_eq_natLog (n : ℕ) : logFloor n = (Nat.log 3 n : ℤ) := by
  rw [logFloor, show (3 : ℝ) = ((3 : ℕ) : ℝ) from rfl,
    Real.floor_logb_natCast (Nat.cast_nonneg n), Int.log_natCast]

/-- The exact one-step identity, expressed without truncated subtraction. -/
theorem log_step_balance {n : ℕ} (hn : 0 < n) :
    Nat.log 3 (shortcut n) + (if LeadingTernaryOne n then 1 else 0) =
      Nat.log 3 n + (if Odd n then 1 else 0) := by
  have hlo := Nat.pow_log_le_self 3 hn.ne'
  have hhi := Nat.lt_pow_succ_log_self (by decide : 1 < 3) n
  have hp : 0 < 3 ^ Nat.log 3 n := by positivity
  have htpos := shortcut_pos hn
  by_cases he : Even n
  · have ho : ¬ Odd n := Nat.not_odd_iff_even.mpr he
    have ht : 2 * shortcut n = n := Terras.two_mul_accelerated_eq_of_even he
    by_cases hd : LeadingTernaryOne n
    · by_cases ha0 : Nat.log 3 n = 0
      · have hh : n < 2 := by simpa [LeadingTernaryOne, ha0] using hd
        have hm := Nat.even_iff.mp he
        omega
      · obtain ⟨a, ha⟩ := Nat.exists_eq_succ_of_ne_zero ha0
        have hda : n < 2 * 3 ^ (a + 1) := by simpa [LeadingTernaryOne, ha] using hd
        rw [ha, pow_succ] at hlo
        have hpow : 3 ^ a ≤ shortcut n := by omega
        have hpow' : shortcut n < 3 ^ (a + 1) := by omega
        rw [Nat.log_eq_of_pow_le_of_lt_pow hpow hpow']
        simp [hd, ho, ha]
    · have hda : 2 * 3 ^ Nat.log 3 n ≤ n := by
        simpa [LeadingTernaryOne] using hd
      have hpow : 3 ^ Nat.log 3 n ≤ shortcut n := by omega
      have hpow' : shortcut n < 3 ^ (Nat.log 3 n + 1) := by omega
      rw [Nat.log_eq_of_pow_le_of_lt_pow hpow hpow']
      simp [hd, ho]
  · have ho := Nat.not_even_iff_odd.mp he
    have ht : 2 * shortcut n = 3 * n + 1 := Terras.two_mul_accelerated_eq_of_not_even he
    by_cases hd : LeadingTernaryOne n
    · have hda : n < 2 * 3 ^ Nat.log 3 n := hd
      have hpow : 3 ^ Nat.log 3 n ≤ shortcut n := by omega
      have hpow' : shortcut n < 3 ^ (Nat.log 3 n + 1) := by
        rw [pow_succ]
        omega
      rw [Nat.log_eq_of_pow_le_of_lt_pow hpow hpow']
      simp [hd, ho]
    · have hda : 2 * 3 ^ Nat.log 3 n ≤ n := by
        simpa [LeadingTernaryOne] using hd
      have hpow : 3 ^ (Nat.log 3 n + 1) ≤ shortcut n := by
        rw [pow_succ]
        omega
      have hpow' : shortcut n < 3 ^ (Nat.log 3 n + 1 + 1) := by
        rw [pow_succ] at hhi
        rw [pow_succ, pow_succ]
        omega
      rw [Nat.log_eq_of_pow_le_of_lt_pow hpow hpow']
      simp [hd, ho]

def oddCount (n N : ℕ) : ℕ := ∑ k ∈ range N, if Odd (orbit n k) then 1 else 0

def leadingOneCount (n N : ℕ) : ℕ :=
  ∑ k ∈ range N, if LeadingTernaryOne (orbit n k) then 1 else 0

/-- Proposition `prop:floor`, including the empty segment. -/
theorem log_floor_identity {n : ℕ} (hn : 0 < n) (N : ℕ) :
    (oddCount n N : ℤ) - leadingOneCount n N = logFloor (orbit n N) - logFloor n := by
  have hbal : Nat.log 3 (orbit n N) + leadingOneCount n N =
      Nat.log 3 n + oddCount n N := by
    induction N with
    | zero => simp [leadingOneCount, oddCount]
    | succ N ih =>
        have hs := log_step_balance (orbit_pos hn N)
        simp only [leadingOneCount, oddCount, sum_range_succ] at ih ⊢
        rw [orbit_succ]
        omega
  simp only [logFloor_eq_natLog]
  omega

/-- Every positive shortcut cycle has equal odd and leading-ternary-one counts. -/
theorem cycle_oddCount_eq_leadingOneCount {n N : ℕ} (hn : 0 < n)
    (hcycle : orbit n N = n) : oddCount n N = leadingOneCount n N := by
  have h := log_floor_identity hn N
  rw [hcycle, sub_self] at h
  omega

end Collatz.WholeDescentBenford
