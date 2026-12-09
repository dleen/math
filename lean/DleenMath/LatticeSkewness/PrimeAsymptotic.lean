import DleenMath.LatticeSkewness.PrimeModulus

/-!
# The prime modulus expansion

An explicit error bound strengthens the Section 5 asymptotic expansion.
-/

namespace DleenMath.LatticeSkewness

noncomputable section

/-- The exact prime modulus identity before division. -/
theorem cyclotomicModulus_prime_mul (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    (cyclotomicModulus p : ℝ) * ((p : ℝ) ^ 2 - 1) = (p : ℝ) ^ (2 * p) - 1 := by
  have hp' : p.Prime := Fact.out
  have hodd := hp'.odd_of_ne_two hp
  have hfactor (r : ℤ) : (cyclotomicFactor p r : ℤ) = geometricSum p r := by
    rw [cyclotomicFactor, Int.natCast_natAbs, Polynomial.cyclotomic_prime ℤ p]
    simp only [Polynomial.eval_finsetSum, Polynomial.eval_pow, Polynomial.eval_X]
    change |geometricSum p r| = geometricSum p r
    exact abs_of_pos (hodd.geom_sum_pos (x := r))
  have hmod : (cyclotomicModulus p : ℤ) = geometricSum p (p : ℤ) * geometricSum p (-(p : ℤ)) := by
    rw [cyclotomicModulus, Nat.cast_mul, hfactor, hfactor]
  have hm := geometricSum_mul_neg p hodd (p : ℤ)
  rw [← hmod] at hm
  exact_mod_cast hm

/-- `log M = (2p-2) log p + O(p⁻²)`, with explicit nonnegative error. -/
theorem log_cyclotomicModulus_prime_bounds (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    0 ≤ Real.log (cyclotomicModulus p : ℝ) - (2 * (p : ℝ) - 2) * Real.log p ∧
      Real.log (cyclotomicModulus p : ℝ) - (2 * (p : ℝ) - 2) * Real.log p ≤ 2 / (p : ℝ) ^ 2 := by
  have hp' : p.Prime := Fact.out
  have hpN : 2 ≤ p := hp'.two_le
  have hpR : (2 : ℝ) ≤ p := by exact_mod_cast hp'.two_le
  have hp0 : (0 : ℝ) < p := by linarith
  let A : ℝ := (p : ℝ) ^ (2 * p - 2)
  let D : ℝ := (p : ℝ) ^ 2 - 1
  let M : ℝ := cyclotomicModulus p
  have hA : 0 < A := by positivity
  have hD : 0 < D := by dsimp [D]; nlinarith
  have hM : 0 < M := by dsimp only [M]; exact_mod_cast cyclotomicModulus_pos hp'.one_lt (hp'.odd_of_ne_two hp)
  have hA₁ : 1 ≤ A := one_le_pow₀ (by linarith : (1 : ℝ) ≤ p)
  have hpow : A * (p : ℝ) ^ 2 = (p : ℝ) ^ (2 * p) := by
    dsimp only [A]
    rw [← pow_add, Nat.sub_add_cancel (by omega : 2 ≤ 2 * p)]
  have hm : M * D = A * (p : ℝ) ^ 2 - 1 := by
    rw [hpow]
    exact cyclotomicModulus_prime_mul p hp
  have hMA : A ≤ M := by dsimp only [D] at hD hm; nlinarith
  have hratio : M / A ≤ (p : ℝ) ^ 2 / D := by
    apply (div_le_div_iff₀ hA hD).mpr
    nlinarith
  have hlog : Real.log (M / A) =
      Real.log (cyclotomicModulus p : ℝ) - (2 * (p : ℝ) - 2) * Real.log p := by
    rw [Real.log_div hM.ne' hA.ne']
    dsimp only [A, M]
    rw [Real.log_pow]
    have hcast : ((2 * p - 2 : ℕ) : ℝ) = 2 * (p : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega : 2 ≤ 2 * p)]
      push_cast
      rfl
    rw [hcast]
  rw [← hlog]
  constructor
  · exact Real.log_nonneg ((one_le_div hA).mpr hMA)
  · have hl := Real.log_le_sub_one_of_pos (div_pos hM hA)
    have hr : (p : ℝ) ^ 2 / D - 1 = 1 / D := by
      apply (eq_div_iff hD.ne').mpr
      rw [sub_mul, div_mul_cancel₀ _ hD.ne', one_mul]
      dsimp [D]
      ring
    have hDsmall : 1 / D ≤ 2 / (p : ℝ) ^ 2 := by
      apply (div_le_div_iff₀ hD (sq_pos_of_pos hp0)).mpr
      dsimp [D]
      nlinarith
    exact hl.trans ((sub_le_sub_right hratio 1).trans (hr.le.trans hDsmall))

end

end DleenMath.LatticeSkewness
