import DleenMath.IntervalEndpoints.MorseProducts
import DleenMath.IntervalEndpoints.PeriodicGaps

/-!
# The eventually-plus branch for generalized Morse gaps

These results realize the actual paired calendar word on odd-denominator
rationals and exclude integer starts, for every odd multiplier at least three.
They do not assert the unproved nonperiodic/unbounded branch.
-/
namespace DleenMath.IntervalEndpoints

/-- The complete eventually-plus branch of `thm:gaps-morse-all-p`, with an
actual rational orbit, its parity digits, and the strict starting interval. -/
theorem morse_eventually_plus_rational_start (p : ℤ) (hp : 3 ≤ p)
    (hodd : p % 2 = 1) (c : ℕ → ℤ) (g₀ g₁ K : ℕ)
    (hg₀ : 0 < g₀) (hg₁ : 0 < g₁) (hne : g₀ ≠ g₁)
    (hplus : ∀ k ≥ K, c k = 1) :
    ∃ y : ℕ → ℚ,
      (∀ n, (y n).den % 2 = 1) ∧
      (∀ n, 2 * y (n + 1) = p * y n + morseParity c g₀ g₁ n) ∧
      (∀ n, (y n).num % 2 = morseParity c g₀ g₁ n) ∧
      -1 / ((p : ℚ) - 2) < y 0 ∧ y 0 < 0 := by
  let e := morseParity c g₀ g₁
  let L := (g₀ + g₁) * 2 ^ K
  have hL : 0 < L := by dsimp [L]; positivity
  have hsL : g₀ + g₁ ≤ L := by
    dsimp [L]
    have hpow : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    nlinarith
  have hper : ∀ n, e (n + L) = e n :=
    morseParity_periodic_of_eventually_plus c g₀ g₁ K (by omega) hplus
  have hden : (p : ℚ) ^ L - 2 ^ L ≠ 0 := by
    have hlt : (2 : ℚ) ^ L < (p : ℚ) ^ L :=
      pow_lt_pow_left₀ (by exact_mod_cast (by omega : (2 : ℤ) < p)) (by norm_num) (by omega)
    linarith
  have hbinary (n : ℕ) : e n = 0 ∨ e n = 1 := morseParity_binary c g₀ g₁ n
  have hone : ∃ n < L, e n = 1 := ⟨0, hL, morseParity_zero c g₀ g₁⟩
  obtain ⟨j, hj, hjzero⟩ := morseParity_contains_zero c g₀ g₁ hg₀ hg₁ hne
  let y := fun n => periodicBinaryStart p (fun j => e (n + j)) L
  refine ⟨y, ?_, ?_, ?_, ?_⟩
  · intro n
    exact periodicBinaryStart_odd_denominator p hodd _ L hL
  · intro n
    exact periodicBinaryStart_recurrence p e L hden hper n
  · intro n
    exact periodicBinaryStart_parity p hodd e L hL hden hper hbinary n
  · simpa only [y, Nat.zero_add] using periodicBinaryStart_bounds p hp e L (fun n _ => hbinary n) hone
      ⟨j, lt_of_lt_of_le hj hsL, hjzero⟩

/-- Integer exclusion for every eventually-plus generalized Morse word,
including negative starting states and multiplier three. -/
theorem morse_eventually_plus_integer_excluded (p : ℤ) (hp : 3 ≤ p)
    (hodd : p % 2 = 1) (c : ℕ → ℤ) (g₀ g₁ K : ℕ)
    (hg₀ : 0 < g₀) (hg₁ : 0 < g₁) (hne : g₀ ≠ g₁)
    (hplus : ∀ k ≥ K, c k = 1) (x : ℕ → ℤ)
    (hrec : ∀ n, 2 * x (n + 1) = p * x n + morseParity c g₀ g₁ n) : False := by
  let L := (g₀ + g₁) * 2 ^ K
  have hL : 0 < L := by dsimp [L]; positivity
  have hsL : g₀ + g₁ ≤ L := by
    dsimp [L]
    have hpow : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    nlinarith
  have hcop : IsCoprime p 2 := by
    refine ⟨1, -(p / 2), ?_⟩
    have h := Int.emod_add_mul_ediv p 2
    rw [hodd] at h
    nlinarith
  have hper := morseParity_periodic_of_eventually_plus c g₀ g₁ K (by omega) hplus
  apply periodic_binary_integer_excluded p hp hcop x (morseParity c g₀ g₁) L hL hrec
    hper (fun j _ => morseParity_binary c g₀ g₁ j) ⟨0, hL, morseParity_zero c g₀ g₁⟩
  obtain ⟨j, hj, hjzero⟩ := morseParity_contains_zero c g₀ g₁ hg₀ hg₁ hne
  exact ⟨j, lt_of_lt_of_le hj hsL, hjzero⟩

end DleenMath.IntervalEndpoints
