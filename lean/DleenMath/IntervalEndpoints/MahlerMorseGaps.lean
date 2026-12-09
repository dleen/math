import DleenMath.IntervalEndpoints.MorseGaps
import Mathlib.Data.Fintype.Pigeonhole

/-!
# Nonperiodicity of the actual Morse calendar word

The recovery of the input signs is proved for the parity word itself, including
arbitrary eventual periods. This is the bounded-orbit part of the rational-start
dichotomy; exclusion of unbounded rational orbits requires additional input.
-/

namespace DleenMath.IntervalEndpoints

private theorem morseParity_decode (c : ℕ → ℤ) (g₀ g₁ : ℕ)
    (hg₀ : 0 < g₀) (hg₁ : 0 < g₁) (hne : g₀ ≠ g₁) (j : ℕ) :
    morseParity c g₀ g₁ ((g₀ + g₁) * j + g₀) =
      if morseSign c j = 1 then 1 else 0 := by
  have hs : 0 < g₀ + g₁ := by omega
  have hlt : g₀ < g₀ + g₁ := by omega
  unfold morseParity
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt,
    Nat.mul_add_div hs, Nat.div_eq_of_lt hlt, Nat.add_zero]
  split_ifs <;> simp_all

/-- Eventual periodicity of the actual calendar parity word forces eventual
plus signs, with no assumption on the alignment of its period. -/
theorem morseParity_eventually_plus_of_eventually_periodic
    (c : ℕ → ℤ) (hc : ∀ k, c k = 1 ∨ c k = -1)
    (g₀ g₁ : ℕ) (hg₀ : 0 < g₀) (hg₁ : 0 < g₁) (hne : g₀ ≠ g₁)
    (N d : ℕ) (hd : 0 < d)
    (hper : ∀ n ≥ N, morseParity c g₀ g₁ (n + d) = morseParity c g₀ g₁ n) :
    ∃ K, ∀ k ≥ K, c k = 1 := by
  have hmul (k n : ℕ) (hn : N ≤ n) :
      morseParity c g₀ g₁ (n + k * d) = morseParity c g₀ g₁ n := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Nat.succ_mul, ← Nat.add_assoc, hper _ (by omega), ih]
  apply morseSign_eventually_plus_of_eventually_periodic c hc N d hd
  intro j hj
  have hN : N ≤ (g₀ + g₁) * j + g₀ := by nlinarith
  have heq := hmul (g₀ + g₁) ((g₀ + g₁) * j + g₀) hN
  rw [show (g₀ + g₁) * j + g₀ + (g₀ + g₁) * d =
    (g₀ + g₁) * (j + d) + g₀ by ring] at heq
  rw [morseParity_decode c g₀ g₁ hg₀ hg₁ hne,
    morseParity_decode c g₀ g₁ hg₀ hg₁ hne] at heq
  have hs (n : ℕ) : morseSign c n = 1 ∨ morseSign c n = -1 :=
    mul_self_eq_one_iff.mp (morseSign_sq c hc n)
  rcases hs (j + d) with h | h <;> rcases hs j with h' | h' <;>
    simp_all

/-- The eventual-periodicity dichotomy for the actual parity digits. -/
theorem morseParity_eventually_periodic_iff
    (c : ℕ → ℤ) (hc : ∀ k, c k = 1 ∨ c k = -1)
    (g₀ g₁ : ℕ) (hg₀ : 0 < g₀) (hg₁ : 0 < g₁) (hne : g₀ ≠ g₁) :
    (∃ N d : ℕ, 0 < d ∧ ∀ n ≥ N,
      morseParity c g₀ g₁ (n + d) = morseParity c g₀ g₁ n) ↔
      ∃ K, ∀ k ≥ K, c k = 1 := by
  constructor
  · rintro ⟨N, d, hd, hper⟩
    exact morseParity_eventually_plus_of_eventually_periodic c hc
      g₀ g₁ hg₀ hg₁ hne N d hd hper
  · rintro ⟨K, hK⟩
    exact ⟨0, (g₀ + g₁) * 2 ^ K, by positivity, fun n _ =>
      morseParity_periodic_of_eventually_plus c g₀ g₁ K (by omega) hK n⟩

/-- In particular the all-minus calendar word is not eventually periodic. -/
theorem thueMorseParity_not_eventually_periodic
    (g₀ g₁ : ℕ) (hg₀ : 0 < g₀) (hg₁ : 0 < g₁) (hne : g₀ ≠ g₁) :
    ¬ ∃ N d : ℕ, 0 < d ∧ ∀ n ≥ N,
      morseParity (fun _ => -1) g₀ g₁ (n + d) = morseParity (fun _ => -1) g₀ g₁ n := by
  rw [morseParity_eventually_periodic_iff _ (by simp) g₀ g₁ hg₀ hg₁ hne]
  rintro ⟨K, hK⟩
  have := hK K le_rfl
  norm_num at this

/-- A bounded integer lift with a fixed odd denominator has eventually-plus
input signs. This proves the bounded-orbit implication in the paper directly
from the deterministic parity recurrence. -/
theorem morse_bounded_scaled_orbit_eventually_plus
    (p D : ℤ) (hodd : p % 2 = 1) (hD : D % 2 = 1)
    (c : ℕ → ℤ) (hc : ∀ k, c k = 1 ∨ c k = -1)
    (g₀ g₁ : ℕ) (hg₀ : 0 < g₀) (hg₁ : 0 < g₁) (hne : g₀ ≠ g₁)
    (x : ℕ → ℤ) (B : ℤ) (hbound : ∀ n, |x n| ≤ B)
    (hrec : ∀ n, 2 * x (n + 1) = p * x n + D * morseParity c g₀ g₁ n) :
    ∃ K, ∀ k ≥ K, c k = 1 := by
  have hpar (n : ℕ) : x n % 2 = morseParity c g₀ g₁ n := by
    have hm : (p * x n + D * morseParity c g₀ g₁ n) % 2 = 0 := by
      rw [← hrec]
      omega
    have hpmod : (p * x n) % 2 = x n % 2 := by
      rw [Int.mul_emod, hodd, one_mul, Int.emod_emod]
    have hDmod : (D * morseParity c g₀ g₁ n) % 2 = morseParity c g₀ g₁ n % 2 := by
      rw [Int.mul_emod, hD, one_mul, Int.emod_emod]
    rw [Int.add_emod, hpmod, hDmod] at hm
    rcases morseParity_binary c g₀ g₁ n with h | h <;> rw [h] at hm ⊢ <;> omega
  let f : ℕ → Set.Icc (-B) B := fun n => ⟨x n, abs_le.mp (hbound n)⟩
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite f
  have hxij : x i = x j := congrArg Subtype.val heq
  have hstep (i j : ℕ) (h : x i = x j) : x (i + 1) = x (j + 1) := by
    have he : morseParity c g₀ g₁ i = morseParity c g₀ g₁ j := by rw [← hpar, ← hpar, h]
    have hi := hrec i
    have hj := hrec j
    rw [h, he] at hi
    omega
  have htail (k : ℕ) : morseParity c g₀ g₁ (i + k) = morseParity c g₀ g₁ (j + k) := by
    have hstates (k : ℕ) : x (i + k) = x (j + k) := by
      induction k with
      | zero => simpa using hxij
      | succ k ih => simpa only [Nat.add_assoc] using hstep _ _ ih
    rw [← hpar, ← hpar, hstates]
  rcases lt_or_gt_of_ne hij with hij | hij
  · apply morseParity_eventually_plus_of_eventually_periodic c hc
      g₀ g₁ hg₀ hg₁ hne i (j - i) (by omega)
    intro n hn
    simpa only [show i + (n - i) = n by omega,
      show j + (n - i) = n + (j - i) by omega] using (htail (n - i)).symm
  · apply morseParity_eventually_plus_of_eventually_periodic c hc
      g₀ g₁ hg₀ hg₁ hne j (i - j) (by omega)
    intro n hn
    simpa only [show j + (n - j) = n by omega,
      show i + (n - j) = n + (i - j) by omega] using htail (n - j)

/-- Every bounded integer orbit is excluded, for every Morse sign stream.
The unbounded branch is separate from this theorem. -/
theorem morse_bounded_integer_excluded
    (p : ℤ) (hp : 3 ≤ p) (hodd : p % 2 = 1)
    (c : ℕ → ℤ) (hc : ∀ k, c k = 1 ∨ c k = -1)
    (g₀ g₁ : ℕ) (hg₀ : 0 < g₀) (hg₁ : 0 < g₁) (hne : g₀ ≠ g₁)
    (x : ℕ → ℤ) (B : ℤ) (hbound : ∀ n, |x n| ≤ B)
    (hrec : ∀ n, 2 * x (n + 1) = p * x n + morseParity c g₀ g₁ n) : False := by
  obtain ⟨K, hK⟩ := morse_bounded_scaled_orbit_eventually_plus
    p 1 hodd (by decide) c hc g₀ g₁ hg₀ hg₁ hne x B hbound (by simpa using hrec)
  exact morse_eventually_plus_integer_excluded p hp hodd c g₀ g₁ K hg₀ hg₁ hne hK x hrec

end DleenMath.IntervalEndpoints
