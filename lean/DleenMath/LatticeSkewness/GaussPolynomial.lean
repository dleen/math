import DleenMath.LatticeSkewness.Arithmetic

/-!
# The prime Gauss identity as an integral polynomial congruence

The complex Gauss identity descends to divisibility by the integral cyclotomic
polynomial. It therefore holds in composite residue rings as well.
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

def primeGaussPolynomial (p : ℕ) [Fact p.Prime] : Polynomial ℤ :=
  ∑ t : ZMod p, Polynomial.C (quadraticChar (ZMod p) t) * Polynomial.X ^ t.val

theorem primeGaussPolynomial_aeval (p : ℕ) [Fact p.Prime] (U : ℂ) :
    Polynomial.aeval U (primeGaussPolynomial p) = primeGaussSum p U := by
  simp [primeGaussPolynomial, primeGaussSum]

/-- The prime Gauss identity modulo `Φ_p`, over the integers. -/
theorem primeGaussPolynomial_sq_congruence (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    Polynomial.cyclotomic p ℤ ∣ primeGaussPolynomial p ^ 2 -
      Polynomial.C (quadraticChar (ZMod p) (-1) * (p : ℤ)) := by
  have hp' : p.Prime := Fact.out
  let U := Complex.exp (2 * Real.pi * Complex.I / p)
  have hU : IsPrimitiveRoot U p := Complex.isPrimitiveRoot_exp p hp'.ne_zero
  rw [Polynomial.cyclotomic_eq_minpoly hU hp'.pos]
  apply minpoly.isIntegrallyClosed_dvd (hU.isIntegral hp'.pos)
  rw [map_sub, map_pow, primeGaussPolynomial_aeval, Polynomial.aeval_C,
    primeGaussSum_sq p hp hU]
  simp

/-- Evaluation of the integral congruence in any commutative ring. -/
theorem primeGaussPolynomial_sq_eval (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    {S : Type*} [CommRing S] (U : S)
    (hU : (Polynomial.cyclotomic p ℤ).eval₂ (Int.castRingHom S) U = 0) :
    ((primeGaussPolynomial p).eval₂ (Int.castRingHom S) U) ^ 2 =
      (quadraticChar (ZMod p) (-1) : S) * (p : S) := by
  have h := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (Int.castRingHom S) U
    (primeGaussPolynomial_sq_congruence p hp) hU
  apply sub_eq_zero.mp
  simpa only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_C,
    Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast] using h

end

end DleenMath.LatticeSkewness
