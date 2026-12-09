import DleenMath.IntervalEndpoints.GapHeights
import DleenMath.IntervalEndpoints.MorsePadicValue

/-!
# Finite arithmetic-progression approximants

The recurrence telescopes at the exact quadratic calendar times. Its
remainder gives the order of approximation used by the height argument.
-/

namespace DleenMath.IntervalEndpoints

/-- Calendar length of the first `j` gaps of sizes `b+a*k`. -/
def progressionTime (a b j : ℕ) : ℕ :=
  ∑ k ∈ Finset.range j, (b + a * k)

theorem progressionTime_formula (a b j : ℕ) :
    2 * progressionTime a b j = 2 * b * j + a * j * (j - 1) := by
  apply arithmetic_gap_times _ a b (by simp [progressionTime]) _ j
  intro k
  simp [progressionTime, Finset.sum_range_succ, add_assoc]

/-- Exact finite telescoping of the AP recurrence at an arbitrary gap
index, with the endpoint state retained. -/
theorem progression_recurrence_telescope {R : Type*} [CommRing R]
    (a b n m : ℕ) (r : R) (Z : ℕ → R)
    (hrec : ∀ j < m, Z (n + j) = 1 + r ^ (b + a * (n + j)) * Z (n + j + 1)) :
    Z n = (∑ j ∈ Finset.range m, r ^ progressionTime a (b + a * n) j) +
      r ^ progressionTime a (b + a * n) m * Z (n + m) := by
  induction m with
  | zero => simp [progressionTime]
  | succ m ih =>
    have hi := ih (fun j hj => hrec j (by omega))
    have hm := hrec m (by omega)
    rw [hi, Finset.sum_range_succ, hm]
    rw [show progressionTime a (b + a * n) (m + 1) =
      progressionTime a (b + a * n) m + (b + a * (n + m)) by
        simp only [progressionTime, Finset.sum_range_succ, Nat.mul_add, add_assoc]]
    rw [pow_add, Nat.add_assoc]
    ring

/-- The finite AP approximant has 2-adic error of order at least the
full calendar length, including the quadratic term in the gap index. -/
theorem progression_approximation_norm (a b n m : ℕ) (Z : ℕ → ℤ)
    (hrec : ∀ j < m, (Z (n + j) : ℚ_[2]) =
      1 + (2 / 5 : ℚ_[2]) ^ (b + a * (n + j)) * Z (n + j + 1)) :
    ‖(Z n : ℚ_[2]) - ∑ j ∈ Finset.range m, (2 / 5 : ℚ_[2]) ^ progressionTime a (b + a * n) j‖ ≤
      (1 / 2 : ℝ) ^ progressionTime a (b + a * n) m := by
  have h := progression_recurrence_telescope a b n m (2 / 5 : ℚ_[2]) (fun j => (Z j : ℚ_[2])) hrec
  have hr : ‖(2 / 5 : ℚ_[2])‖ = 1 / 2 := by
    simpa using two_div_odd_norm 5 (by decide)
  rw [h, add_sub_cancel_left, norm_mul, norm_pow, hr]
  exact mul_le_of_le_one_right (by positivity) (Padic.norm_int_le_one _)

/-- The initial prescribed gap alone gives a uniform logarithmic height
bound, effective when the intercept of the progression is large. -/
theorem five_first_gap_height (z : ℤ) (b : ℕ) (hb : 0 < b)
    (hone : carry 5 2 (ceilingOrbit 5 2 z) 0 = 1)
    (hzero : ∀ j, 0 < j → j < b → carry 5 2 (ceilingOrbit 5 2 z) j = 0) :
    (b : ℝ) * Real.log 2 ≤ Real.log (5 * |(z : ℝ)| + 3) := by
  have he := prescribed_gap 5 2 (ceilingOrbit 5 2 z)
    (carry 5 2 (ceilingOrbit 5 2 z)) 0 b hb
    (fun j _ => by simp only [Nat.zero_add, carry]; ring) hone hzero
  simp only [Nat.zero_add, ceilingOrbit_zero] at he
  have hfac : (5 : ℤ) ^ b * z + 5 ^ (b - 1) = 5 ^ (b - 1) * (5 * z + 1) := by
    nth_rw 1 [show b = (b - 1) + 1 by omega]
    rw [pow_succ]
    ring
  have hdvd : (2 : ℤ) ^ b ∣ 5 * z + 1 := by
    have hcop : IsCoprime (2 : ℤ) 5 := by norm_num
    apply (hcop.pow (m := b) (n := b - 1)).dvd_of_dvd_mul_left
    exact ⟨ceilingOrbit 5 2 z b, by rw [← hfac, he]⟩
  have hne : 5 * z + 1 ≠ 0 := by omega
  have hsize : (2 : ℝ) ^ b ≤ |(5 : ℝ) * z + 1| := by
    exact_mod_cast Int.le_abs_of_dvd hne hdvd
  have htri := abs_add_le ((5 : ℝ) * z) 1
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5), abs_one] at htri
  rw [← Real.log_pow]
  apply Real.log_le_log (by positivity)
  linarith

end DleenMath.IntervalEndpoints
