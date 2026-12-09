import DleenMath.LatticeSkewness.PrimeKernel

/-!
# The exact prime modulus in Sections 4 and 5
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

theorem cyclotomicModulus_prime_eq (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    cyclotomicModulus p = (p ^ (2 * p) - 1) / (p ^ 2 - 1) := by
  have hp' : p.Prime := Fact.out
  have hodd := hp'.odd_of_ne_two hp
  have hΦ (r : ℤ) : (Polynomial.cyclotomic p ℤ).eval r = geometricSum p r := by
    rw [Polynomial.cyclotomic_prime ℤ p]
    simp [geometricSum]
  have hfactor (r : ℤ) : (cyclotomicFactor p r : ℤ) = geometricSum p r := by
    rw [cyclotomicFactor, Int.natCast_natAbs, hΦ]
    exact abs_of_pos (hodd.geom_sum_pos (x := r))
  have hmod : (cyclotomicModulus p : ℤ) = geometricSum p (p : ℤ) * geometricSum p (-(p : ℤ)) := by
    rw [cyclotomicModulus, Nat.cast_mul, hfactor, hfactor]
  have hprod := geometricSum_mul_neg p hodd (p : ℤ)
  rw [← hmod] at hprod
  have htwo : 1 ≤ p ^ 2 := Nat.one_le_pow _ _ hp'.pos
  have hmany : 1 ≤ p ^ (2 * p) := Nat.one_le_pow _ _ hp'.pos
  have hNat : cyclotomicModulus p * (p ^ 2 - 1) = p ^ (2 * p) - 1 := by
    apply Int.natCast_inj.mp
    rw [Nat.cast_mul, Nat.cast_sub htwo, Nat.cast_sub hmany, Nat.cast_pow, Nat.cast_pow, Nat.cast_one]
    exact hprod
  have hfour : 4 ≤ p ^ 2 := by have := hp'.two_le; nlinarith
  have hden : 0 < p ^ 2 - 1 := by omega
  rw [← hNat, Nat.mul_div_cancel _ hden]

/-- The rectangular block already has exactly the prime lower bound printed
in Corollary 5.1, before zero interlacing and dilation. -/
theorem primeRectangular_kernel_l1_lower_exact (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (v : Fin (4 * p + 1) → ℤ)
    (hv : ∀ i, ∑ j, primeRectangularBlock p i j * v j = 0) (hv₀ : v ≠ 0) :
    (((p ^ (2 * p) - 1) / (p ^ 2 - 1) : ℕ) : ℤ) ≤ integerL1 v := by
  rw [← cyclotomicModulus_prime_eq p hp]
  exact primeRectangular_kernel_l1_lower p hp v hv hv₀

end

end DleenMath.LatticeSkewness
