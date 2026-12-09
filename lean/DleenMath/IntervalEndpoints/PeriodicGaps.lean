import DleenMath.IntervalEndpoints.Prescribed
import DleenMath.IntervalEndpoints.ReturnWords

/-!
# Periodic binary words and rational starts

This is the periodic branch of `lem:gaps-morse-value` and
`thm:gaps-morse-all-p`. It applies to every periodic binary word containing
both digits, for every odd multiplier at least three. Identification of the
nonperiodic generalized Morse product is a separate problem.
-/
namespace DleenMath.IntervalEndpoints
open scoped BigOperators

/-- The rational fixed point of the affine lift over one whole period. -/
def periodicBinaryStart (p : ℤ) (c : ℕ → ℤ) (L : ℕ) : ℚ :=
  -(wordCode p 2 c L : ℚ) / ((p : ℚ) ^ L - 2 ^ L)

/-- The all-one word gives exactly the upper geometric numerator. -/
theorem wordCode_ones (p : ℤ) (L : ℕ) :
    (p - 2) * wordCode p 2 (fun _ => 1) L = p ^ L - 2 ^ L := by
  induction L with
  | zero => simp
  | succ L ih => rw [wordCode_succ, pow_succ, pow_succ]; linear_combination p * ih

/-- A binary word containing both letters has numerator strictly between
zero and the all-one numerator. -/
theorem wordCode_binary_strict_bounds (p : ℤ) (hp : 0 < p) (c : ℕ → ℤ) (L : ℕ)
    (hc : ∀ j < L, c j = 0 ∨ c j = 1)
    (hone : ∃ j < L, c j = 1) (hzero : ∃ j < L, c j = 0) :
    0 < wordCode p 2 c L ∧ wordCode p 2 c L < wordCode p 2 (fun _ => 1) L := by
  rw [wordCode_eq_sum, wordCode_eq_sum]
  have hweight (j : ℕ) : 0 < p ^ (L - 1 - j) * 2 ^ j := by positivity
  constructor
  · apply Finset.sum_pos'
    · intro j hj
      have hjc : 0 ≤ c j ∧ c j ≤ 1 := by
        rcases hc j (Finset.mem_range.mp hj) with h | h <;> omega
      exact mul_nonneg (hweight j).le hjc.1
    · obtain ⟨j, hj, ho⟩ := hone
      exact ⟨j, Finset.mem_range.mpr hj, by rw [ho]; simpa using hweight j⟩
  · apply Finset.sum_lt_sum
    · intro j hj
      have hjc : c j ≤ 1 := by
        rcases hc j (Finset.mem_range.mp hj) with h | h <;> omega
      exact mul_le_mul_of_nonneg_left hjc (hweight j).le
    · obtain ⟨j, hj, hz⟩ := hzero
      exact ⟨j, Finset.mem_range.mpr hj, by rw [hz]; simpa using hweight j⟩

/-- The strict rational interval asserted in the periodic part of
`lem:gaps-morse-value`, including multiplier three. -/
theorem periodicBinaryStart_bounds (p : ℤ) (hp : 3 ≤ p) (c : ℕ → ℤ) (L : ℕ)
    (hc : ∀ j < L, c j = 0 ∨ c j = 1)
    (hone : ∃ j < L, c j = 1) (hzero : ∃ j < L, c j = 0) :
    -1 / ((p : ℚ) - 2) < periodicBinaryStart p c L ∧ periodicBinaryStart p c L < 0 := by
  have hb := wordCode_binary_strict_bounds p (by omega) c L hc hone hzero
  have hgeo := wordCode_ones p L
  have hCp : 0 < wordCode p 2 (fun _ => 1) L := lt_trans hb.1 hb.2
  have hdenZ : 0 < p ^ L - 2 ^ L := by nlinarith
  have hden : (0 : ℚ) < (p : ℚ) ^ L - 2 ^ L := by exact_mod_cast hdenZ
  have hpQ : (0 : ℚ) < (p : ℚ) - 2 := by exact_mod_cast (by omega : 0 < p - 2)
  have hgeoQ : ((p : ℚ) - 2) * (wordCode p 2 (fun _ => 1) L : ℚ) =
      (p : ℚ) ^ L - 2 ^ L := by exact_mod_cast hgeo
  have hC : (0 : ℚ) < wordCode p 2 c L := by exact_mod_cast hb.1
  have hlt : (wordCode p 2 c L : ℚ) < wordCode p 2 (fun _ => 1) L := by exact_mod_cast hb.2
  unfold periodicBinaryStart
  constructor
  · apply (div_lt_div_iff₀ hpQ hden).mpr
    nlinarith
  · exact div_neg_of_neg_of_pos (by linarith) hden

/-- No integer can be the start of a nonconstant periodic binary word. -/
theorem periodicBinaryStart_not_integer (p : ℤ) (hp : 3 ≤ p) (c : ℕ → ℤ) (L : ℕ)
    (hc : ∀ j < L, c j = 0 ∨ c j = 1)
    (hone : ∃ j < L, c j = 1) (hzero : ∃ j < L, c j = 0) :
    ¬ ∃ z : ℤ, periodicBinaryStart p c L = z := by
  obtain ⟨hlo, hhi⟩ := periodicBinaryStart_bounds p hp c L hc hone hzero
  have hpQ : (1 : ℚ) ≤ (p : ℚ) - 2 := by exact_mod_cast (by omega : 1 ≤ p - 2)
  have hrec : (1 : ℚ) / ((p : ℚ) - 2) ≤ 1 := (div_le_one (by linarith)).mpr hpQ
  rintro ⟨z, hz⟩
  rw [hz] at hlo hhi
  have hl : (-1 : ℚ) < z := by rw [neg_div] at hlo; linarith
  have hz1 : -1 < z := by exact_mod_cast hl
  have hz2 : z < 0 := by exact_mod_cast hhi
  omega

/-- Rotation of a period preserves the word numerator up to the exact
single-step affine recurrence. -/
theorem periodic_wordCode_rotate (p : ℤ) (c : ℕ → ℤ) (L : ℕ)
    (hper : c L = c 0) :
    2 * wordCode p 2 (fun j => c (j + 1)) L =
      p * wordCode p 2 c L - (p ^ L - 2 ^ L) * c 0 := by
  have hh := wordCode_head p 2 c L
  rw [wordCode_succ, hper] at hh
  nlinarith

/-- A periodic word gives an actual rational affine orbit at every time. -/
theorem periodicBinaryStart_recurrence (p : ℤ) (c : ℕ → ℤ) (L : ℕ)
    (hden : (p : ℚ) ^ L - 2 ^ L ≠ 0) (hper : ∀ n, c (n + L) = c n) (n : ℕ) :
    2 * periodicBinaryStart p (fun j => c (n + 1 + j)) L =
      p * periodicBinaryStart p (fun j => c (n + j)) L + c n := by
  have hh := periodic_wordCode_rotate p (fun j => c (n + j)) L (by simpa using hper n)
  have hshift : (fun j => c (n + (j + 1))) = (fun j => c (n + 1 + j)) := by
    funext j
    congr 1
    omega
  simp only [Nat.add_zero, hshift] at hh
  have hhQ : 2 * (wordCode p 2 (fun j => c (n + 1 + j)) L : ℚ) =
      p * (wordCode p 2 (fun j => c (n + j)) L : ℚ) -
        ((p : ℚ) ^ L - 2 ^ L) * c n := by exact_mod_cast hh
  unfold periodicBinaryStart
  field_simp
  nlinarith

/-- Any integer orbit realizing a periodic binary word would have to start
at its rational fixed point, by the periodic-state theorem. -/
theorem periodic_binary_integer_excluded (p : ℤ) (hp : 3 ≤ p)
    (hcop : IsCoprime p 2) (x c : ℕ → ℤ) (L : ℕ) (hL : 0 < L)
    (hrec : ∀ n, 2 * x (n + 1) = p * x n + c n)
    (hper : ∀ n, c (n + L) = c n)
    (hc : ∀ j < L, c j = 0 ∨ c j = 1)
    (hone : ∃ j < L, c j = 1) (hzero : ∃ j < L, c j = 0) : False := by
  have hcarry (n : ℕ) : carry p 2 x n = c n := by unfold carry; linarith [hrec n]
  have hstate := periodic_carries_force_periodic_states p 2 (by norm_num) hcop x 0 L
    (fun n _ => by rw [hcarry, hcarry, hper]) 0 (by omega)
  simp only [Nat.zero_add] at hstate
  have hiter := finite_iteration p 2 x c 0 L (fun j _ => by simpa using hrec j)
  simp only [Nat.zero_add, hstate] at hiter
  have hden : (p : ℚ) ^ L - 2 ^ L ≠ 0 := by
    have hlt : (2 : ℚ) ^ L < (p : ℚ) ^ L :=
      pow_lt_pow_left₀ (by exact_mod_cast (by omega : (2 : ℤ) < p)) (by norm_num) (by omega)
    linarith
  apply periodicBinaryStart_not_integer p hp c L hc hone hzero
  refine ⟨x 0, ?_⟩
  unfold periodicBinaryStart
  apply (div_eq_iff hden).mpr
  have hi : (2 : ℚ) ^ L * x 0 = (p : ℚ) ^ L * x 0 + wordCode p 2 c L := by
    exact_mod_cast hiter
  nlinarith

/-- Every periodic start has odd reduced denominator when the multiplier is
odd, independently of the choice of integer digits. -/
theorem periodicBinaryStart_odd_denominator (p : ℤ) (hp : p % 2 = 1)
    (c : ℕ → ℤ) (L : ℕ) (hL : 0 < L) :
    (periodicBinaryStart p c L).den % 2 = 1 := by
  have hmod : (p ^ L - 2 ^ L) % 2 = 1 := by
    have hpmod : Int.ModEq 2 p 1 := by simpa [Int.ModEq] using hp
    have htwo : Int.ModEq 2 (2 : ℤ) 0 := by decide
    have hm := (hpmod.pow L).sub (htwo.pow L)
    simpa [Int.ModEq, zero_pow (by omega : L ≠ 0)] using hm
  have hden : ((periodicBinaryStart p c L).den : ℤ) ∣ p ^ L - 2 ^ L := by
    simpa [periodicBinaryStart, Rat.divInt_eq_div] using
      (Rat.den_dvd (-wordCode p 2 c L) (p ^ L - 2 ^ L))
  have hn : ¬ 2 ∣ (periodicBinaryStart p c L).den := by
    intro hd
    have hz : (2 : ℤ) ∣ p ^ L - 2 ^ L := dvd_trans (by exact_mod_cast hd) hden
    have := Int.emod_eq_zero_of_dvd hz
    omega
  omega

/-- On odd-denominator rationals, the affine recurrence determines the
binary digit from the numerator parity. -/
theorem rational_binary_parity (p e : ℤ) (y y' : ℚ) (hp : p % 2 = 1)
    (hy : y.den % 2 = 1) (hy' : y'.den % 2 = 1)
    (he : e = 0 ∨ e = 1) (hrec : 2 * y' = p * y + e) : y.num % 2 = e := by
  have hden : (y.den : ℚ) ≠ 0 := by exact_mod_cast y.den_ne_zero
  have hden' : (y'.den : ℚ) ≠ 0 := by exact_mod_cast y'.den_ne_zero
  have hQ : (2 : ℚ) * y'.num * y.den =
      (p : ℚ) * y.num * y'.den + (e : ℚ) * y.den * y'.den := by
    have h := hrec
    conv_lhs at h => rw [← y'.num_div_den]
    conv_rhs at h => rw [← y.num_div_den]
    field_simp at h
    nlinarith
  have hZ : 2 * y'.num * (y.den : ℤ) =
      p * y.num * (y'.den : ℤ) + e * (y.den : ℤ) * (y'.den : ℤ) := by exact_mod_cast hQ
  have hm := congrArg (fun z : ℤ => z % 2) hZ
  have hyZ : (y.den : ℤ) % 2 = 1 := by exact_mod_cast hy
  have hyZ' : (y'.den : ℤ) % 2 = 1 := by exact_mod_cast hy'
  simp [Int.add_emod, Int.mul_emod, hp, hyZ, hyZ'] at hm
  rcases he with rfl | rfl <;> omega

/-- The rational periodic orbit realizes the prescribed word in the parity
extension, with parity defined by the odd-denominator numerator. -/
theorem periodicBinaryStart_parity (p : ℤ) (hp : p % 2 = 1)
    (c : ℕ → ℤ) (L : ℕ) (hL : 0 < L)
    (hden : (p : ℚ) ^ L - 2 ^ L ≠ 0)
    (hper : ∀ n, c (n + L) = c n) (hc : ∀ n, c n = 0 ∨ c n = 1) (n : ℕ) :
    (periodicBinaryStart p (fun j => c (n + j)) L).num % 2 = c n := by
  apply rational_binary_parity p (c n) _ _ hp
    (periodicBinaryStart_odd_denominator p hp _ L hL)
    (periodicBinaryStart_odd_denominator p hp _ L hL) (hc n)
  exact periodicBinaryStart_recurrence p c L hden hper n

end DleenMath.IntervalEndpoints
