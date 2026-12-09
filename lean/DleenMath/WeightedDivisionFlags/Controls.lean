import DleenMath.WeightedDivisionFlags.Weighted

/-!
Kernel-checked integer controls from Paper 17.  Native admission, torsion-field
independence, and number-field ramifications are not inferred from these tests.
The prime certificates concern the literal rational principal-owner formula.
-/

namespace DleenMath.WeightedDivisionFlags

open scoped BigOperators

def seed31States : List ℕ :=
  [31, 47, 71, 107, 161, 121, 91, 137, 103, 155, 233, 175, 263, 395,
    593, 445, 167, 251, 377, 283, 425, 319, 479, 719, 1079, 1619, 2429]

def seed31Clocks : List ℕ :=
  [1, 1, 1, 1, 2, 2, 1, 2, 1, 1, 2, 1, 1, 1, 2, 3, 1, 1, 2, 1, 2, 1, 1, 1, 1, 1]

def seed31State (i : ℕ) : ℕ := seed31States[i]!
def seed31Clock (i : ℕ) : ℕ := seed31Clocks[i]!
def seed31Cuts : Fin 5 → ℕ := ![4, 12, 14, 24, 26]

theorem seed31_exact_joins : ∀ i : Fin 26,
    1 ≤ seed31Clock i ∧ Odd (seed31State i) ∧ Odd (seed31State (i + 1)) ∧
      2 ^ seed31Clock i * seed31State (i + 1) = 3 * seed31State i + 1 := by decide

theorem seed31_cut_departures : ∀ i : Fin 5,
    seed31State (seed31Cuts i - 1) = (![107, 175, 395, 719, 1619] : Fin 5 → ℕ) i := by decide

theorem seed31_cut_first_exits : ∀ i : Fin 5,
    2 ^ (i.val + 7) < seed31State (seed31Cuts i) ∧
      ∀ t ∈ Finset.range (seed31Cuts i), seed31State t ≤ 2 ^ (i.val + 7) := by decide

theorem seed31_cut_weights : ∀ i : Fin 5,
    2 * seed31Cuts i - 2 = (![6, 22, 26, 46, 50] : Fin 5 → ℕ) i := by decide

/-- Numerator and denominator before cancellation of the native principal ratio. -/
def ownerNumerator31 (i : ℕ) : ℕ :=
  2 ^ (seed31Clock (i - 1) - 1) * (2 * seed31State (i + 1)) *
    (2 * (3 * seed31State (i + 1) + 1))

def ownerDenominator31 (i : ℕ) : ℕ :=
  (3 * seed31State (i - 1)) * (9 * seed31State (i - 2))

theorem prime83_at_cut719 :
    83 ∣ ownerNumerator31 23 ∧ ¬ 83 ^ 2 ∣ ownerNumerator31 23 ∧
      ¬ 83 ∣ ownerDenominator31 23 := by decide

theorem prime83_at_cut1619 :
    83 ∣ ownerDenominator31 25 ∧ ¬ 83 ^ 2 ∣ ownerDenominator31 25 ∧
      ¬ 83 ∣ ownerNumerator31 25 := by decide

theorem prime83_absent_earlier_cuts : ∀ i : Fin 3,
    ¬ 83 ∣ ownerNumerator31 (seed31Cuts ⟨i, by omega⟩ - 1) ∧
      ¬ 83 ∣ ownerDenominator31 (seed31Cuts ⟨i, by omega⟩ - 1) := by decide

def seed31PrivatePrimes : Fin 5 → ℕ := ![47, 31, 89, 479, 347]

set_option maxRecDepth 4096 in
/-- Diagonal valuation-support certificate; each diagonal exponent is exactly one. -/
theorem seed31_private_prime_certificate : ∀ i j : Fin 5,
    (seed31PrivatePrimes i).Prime ∧
    ((seed31PrivatePrimes i ∣ ownerNumerator31 (seed31Cuts j - 1) ∨
      seed31PrivatePrimes i ∣ ownerDenominator31 (seed31Cuts j - 1)) ↔ i = j) ∧
    ¬ seed31PrivatePrimes i ^ 2 ∣ ownerNumerator31 (seed31Cuts j - 1) ∧
    ¬ seed31PrivatePrimes i ^ 2 ∣ ownerDenominator31 (seed31Cuts j - 1) := by decide

theorem seed31_bill_at_83 :
    localBill (52 - 46 - 1) = (2 / 3 : ℝ) * (1 - ((3 : ℝ) ^ 19)⁻¹) := by
  norm_num [localBill, displacementError]

theorem seed31_bill_at_719 : localBill (52 - 50 - 1) = (52 / 81 : ℝ) := by
  norm_num [localBill, displacementError]

/-- Closed clock-one source states, only used here through index 19. -/
def source20State (i : ℕ) : ℕ := 3 ^ i * 2 ^ (20 - i) - 1

theorem source20_clock_one : ∀ i : Fin 19,
    Odd (source20State i) ∧ 2 * source20State (i + 1) = 3 * source20State i + 1 := by decide

def recordMask17 : List ℕ := [0, 1, 0, 1, 1, 0, 1, 0, 1, 1, 0, 1, 0, 1, 0, 1, 1]

/-- Each asserted record is an actual threshold crossing on the increasing prefix. -/
theorem recordMask17_crossings : ∀ i : Fin 17,
    recordMask17[i.val]! = 1 ↔ ∃ j ∈ Finset.range 32,
      source20State (i.val + 2) ≤ 2 ^ j ∧ 2 ^ j < source20State (i.val + 3) := by decide

theorem source20_states_below_search_limit : ∀ i : Fin 20, source20State i < 2 ^ 32 := by decide

/-- The finite search covers every dyadic level, not only a chosen window. -/
theorem recordMask17_all_levels : ∀ i : Fin 17,
    recordMask17[i.val]! = 1 ↔ ∃ j : ℕ,
      source20State (i.val + 2) ≤ 2 ^ j ∧ 2 ^ j < source20State (i.val + 3) := by
  intro i
  constructor
  · intro hi
    obtain ⟨j, _, hj⟩ := (recordMask17_crossings i).mp hi
    exact ⟨j, hj⟩
  · rintro ⟨j, hlo, hhi⟩
    have hbound := source20_states_below_search_limit ⟨i.val + 3, by omega⟩
    have hj : j < 32 := by
      by_contra! hj
      have hp := Nat.pow_le_pow_right (by decide : 0 < 2) hj
      exact (not_lt_of_ge hp) (hhi.trans hbound)
    exact (recordMask17_crossings i).mpr ⟨j, Finset.mem_range.mpr hj, hlo, hhi⟩

set_option maxRecDepth 4096 in
/-- These crossings are first exits from the original seed on the exact clock-one prefix. -/
theorem recordMask17_first_exits : ∀ i : Fin 17,
    recordMask17[i.val]! = 1 ↔ ∃ j ∈ Finset.range 32,
      2 ^ j < source20State (i.val + 3) ∧
      ∀ t ∈ Finset.range (i.val + 3), source20State t ≤ 2 ^ j := by decide

/-- The manuscript prints 11, but the literal mask and actual crossings give 10. -/
theorem recordMask17_count : recordMask17.sum = 10 := by decide

theorem recordMask17_count_ne_eleven : recordMask17.sum ≠ 11 := by
  rw [recordMask17_count]
  decide

theorem recordMask17_no_triple : ∀ i : Fin 15,
    ¬ (recordMask17[i.val]! = 1 ∧ recordMask17[i.val + 1]! = 1 ∧
      recordMask17[i.val + 2]! = 1) := by decide

theorem degree_controls :
    3 ^ (17 + (17 + 2) / 2) = (2541865828329 : ℕ) ∧
    3 ^ (2 * 17 + 2) = (150094635296999121 : ℕ) ∧
    3 ^ 17 = (129140163 : ℕ) ∧ 3 ^ 9 = (19683 : ℕ) ∧
    3 ^ (4 + (4 + 2) / 2) = (2187 : ℕ) ∧ 3 ^ ((10 + 1) / 2 + 1) = (729 : ℕ) := by norm_num

end DleenMath.WeightedDivisionFlags
