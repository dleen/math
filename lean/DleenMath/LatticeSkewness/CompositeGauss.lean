import DleenMath.LatticeSkewness.GaussPolynomial
import DleenMath.LatticeSkewness.CyclotomicModuli

/-!
# Products of prime Gauss polynomials at a squarefree modulus

The CRT prime factors are embedded through the powers `X^(m/p)`. This gives
an integral representative of the composite Gauss square congruence.
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

abbrev PrimeFactor (m : ℕ) := {p : ℕ // p ∈ m.primeFactors}

instance primeFactor_prime {m : ℕ} (p : PrimeFactor m) : Fact p.val.Prime :=
  ⟨Nat.prime_of_mem_primeFactors p.property⟩

def compositeGaussSign (m : ℕ) : ℤ :=
  ∏ p : PrimeFactor m, quadraticChar (ZMod p.val) (-1)

def compositeGaussPolynomial (m : ℕ) : Polynomial ℤ :=
  ∏ p : PrimeFactor m,
    (primeGaussPolynomial p.val).comp (Polynomial.X ^ (m / p.val))

def geometricPolynomial (m : ℕ) : Polynomial ℤ :=
  ∑ i ∈ Finset.range m, Polynomial.X ^ i

def nonunitTransformSign (m : ℕ) : ℤ := -(-1) ^ m.primeFactors.card

def compositeNonunitPolynomial (m : ℕ) : Polynomial ℤ :=
  geometricPolynomial m - ∏ p : PrimeFactor m,
    ((geometricPolynomial p.val).comp (Polynomial.X ^ (m / p.val)) - 1)

theorem compositeGaussSign_sq (m : ℕ) : compositeGaussSign m ^ 2 = 1 := by
  rw [compositeGaussSign, ← Finset.prod_pow]
  have h (p : PrimeFactor m) : quadraticChar (ZMod p.val) (-1) ^ 2 = 1 :=
    quadraticChar_sq_one (neg_ne_zero.mpr one_ne_zero)
  simp only [h, Finset.prod_const_one]

theorem compositeGaussSign_eq_one_or_neg_one (m : ℕ) :
    compositeGaussSign m = 1 ∨ compositeGaussSign m = -1 :=
  sq_eq_one_iff.mp (compositeGaussSign_sq m)

private theorem primitive_prime_factor {m : ℕ} (hm : 0 < m) {U : ℂ}
    (hU : IsPrimitiveRoot U m) (p : PrimeFactor m) :
    IsPrimitiveRoot (U ^ (m / p.val)) p.val :=
  IsPrimitiveRoot.pow hm hU (Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors p.property)).symm

/-- The composite Gauss square identity at every primitive root. -/
theorem compositeGaussPolynomial_sq_aeval {m : ℕ} (hm : 1 < m)
    (hodd : Odd m) (hsq : Squarefree m) {U : ℂ} (hU : IsPrimitiveRoot U m) :
    Polynomial.aeval U (compositeGaussPolynomial m) ^ 2 =
      (compositeGaussSign m : ℂ) * m := by
  have heval : Polynomial.aeval U (compositeGaussPolynomial m) =
      ∏ p : PrimeFactor m, primeGaussSum p.val (U ^ (m / p.val)) := by
    simp [compositeGaussPolynomial, Polynomial.aeval_comp, primeGaussPolynomial_aeval]
  rw [heval, ← Finset.prod_pow]
  have hprime (p : PrimeFactor m) :
      primeGaussSum p.val (U ^ (m / p.val)) ^ 2 =
        (quadraticChar (ZMod p.val) (-1) : ℂ) * p.val :=
    primeGaussSum_sq p.val (hodd.ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactors p.property))
      (primitive_prime_factor (Nat.zero_lt_of_lt hm) hU p)
  simp only [hprime, Finset.prod_mul_distrib]
  have hprod : (∏ p : PrimeFactor m, p.val) = m := by
    change (∏ p : m.primeFactors, (p : ℕ)) = m
    exact (Finset.prod_coe_sort m.primeFactors (fun p : ℕ => p)).trans
      (Nat.prod_primeFactors_of_squarefree hsq)
  have hcast : (∏ p : PrimeFactor m, (p.val : ℂ)) = (m : ℂ) := by
    exact_mod_cast hprod
  rw [hcast]
  congr 1
  simp only [compositeGaussSign, Int.cast_prod]

/-- The composite identity as an integral congruence, so it can be evaluated
in the two finite CRT rings. -/
theorem compositeGaussPolynomial_sq_congruence {m : ℕ} (hm : 1 < m)
    (hodd : Odd m) (hsq : Squarefree m) :
    Polynomial.cyclotomic m ℤ ∣ compositeGaussPolynomial m ^ 2 -
      Polynomial.C (compositeGaussSign m * (m : ℤ)) := by
  let U := Complex.exp (2 * Real.pi * Complex.I / m)
  have hU : IsPrimitiveRoot U m := Complex.isPrimitiveRoot_exp m (by omega)
  rw [Polynomial.cyclotomic_eq_minpoly hU (Nat.zero_lt_of_lt hm)]
  apply minpoly.isIntegrallyClosed_dvd (hU.isIntegral (Nat.zero_lt_of_lt hm))
  rw [map_sub, map_pow, compositeGaussPolynomial_sq_aeval hm hodd hsq hU, Polynomial.aeval_C]
  simp

theorem compositeNonunitPolynomial_aeval {m : ℕ} (hm : 1 < m)
    {U : ℂ} (hU : IsPrimitiveRoot U m) :
    Polynomial.aeval U (compositeNonunitPolynomial m) = (nonunitTransformSign m : ℂ) := by
  have hgeom : Polynomial.aeval U (geometricPolynomial m) = 0 := by
    simpa [geometricPolynomial] using hU.geom_sum_eq_zero hm
  have hprime (p : PrimeFactor m) :
      Polynomial.aeval U ((geometricPolynomial p.val).comp (Polynomial.X ^ (m / p.val))) = 0 := by
    simpa [geometricPolynomial, Polynomial.aeval_comp] using
      (primitive_prime_factor (Nat.zero_lt_of_lt hm) hU p).geom_sum_eq_zero
        (Nat.prime_of_mem_primeFactors p.property).one_lt
  simp [compositeNonunitPolynomial, hgeom, hprime, nonunitTransformSign]

theorem compositeNonunitPolynomial_congruence {m : ℕ} (hm : 1 < m) :
    Polynomial.cyclotomic m ℤ ∣ compositeNonunitPolynomial m - Polynomial.C (nonunitTransformSign m) := by
  let U := Complex.exp (2 * Real.pi * Complex.I / m)
  have hU : IsPrimitiveRoot U m := Complex.isPrimitiveRoot_exp m (by omega)
  rw [Polynomial.cyclotomic_eq_minpoly hU (Nat.zero_lt_of_lt hm)]
  apply minpoly.isIntegrallyClosed_dvd (hU.isIntegral (Nat.zero_lt_of_lt hm))
  rw [map_sub, compositeNonunitPolynomial_aeval hm hU, Polynomial.aeval_C]
  simp

/-- Both composite congruences evaluated in an arbitrary commutative ring. -/
theorem composite_gauss_identities {m : ℕ} (hm : 1 < m) (hodd : Odd m) (hsq : Squarefree m)
    {S : Type*} [CommRing S] (U : S)
    (hU : (Polynomial.cyclotomic m ℤ).eval₂ (Int.castRingHom S) U = 0) :
    ((compositeGaussPolynomial m).eval₂ (Int.castRingHom S) U) ^ 2 =
        (compositeGaussSign m : S) * (m : S) ∧
      (compositeNonunitPolynomial m).eval₂ (Int.castRingHom S) U = (nonunitTransformSign m : S) := by
  constructor
  · have h := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (Int.castRingHom S) U
      (compositeGaussPolynomial_sq_congruence hm hodd hsq) hU
    apply sub_eq_zero.mp
    simpa only [Polynomial.eval₂_sub, Polynomial.eval₂_pow, Polynomial.eval₂_C,
      Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast] using h
  · have h := Polynomial.eval₂_eq_zero_of_dvd_of_eval₂_eq_zero (Int.castRingHom S) U
      (compositeNonunitPolynomial_congruence hm) hU
    exact sub_eq_zero.mp (by simpa only [Polynomial.eval₂_sub, Polynomial.eval₂_C,
      Int.coe_castRingHom] using h)

end

end DleenMath.LatticeSkewness
