import DleenMath.LatticeSkewness.WeightedCRT
import DleenMath.LatticeSkewness.LocalRoots

/-!
# Identifying the CRT representative with the manuscript's Jacobi character

The additive CRT coordinates introduce a global sign. Its square is one,
so normalizing by it gives the exact Jacobi Gauss polynomial congruence.
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

def jacobiCharacter (m : ℕ) (j : ZMod m) : ℤ :=
  ∏ p : PrimeFactor m, quadraticChar (ZMod p.val)
    (ZMod.castHom (Nat.dvd_of_mem_primeFactors p.property) (ZMod p.val) j)

def jacobiNormalization (m : ℕ) : ℤ :=
  ∏ p : PrimeFactor m, quadraticChar (ZMod p.val) (((m / p.val : ℕ) : ZMod p.val))

theorem jacobiCharacter_neg_one (m : ℕ) : jacobiCharacter m (-1) = compositeGaussSign m := by
  unfold jacobiCharacter compositeGaussSign
  apply Finset.prod_congr rfl
  intro p _
  apply congrArg (quadraticChar (ZMod p.val))
  simp only [map_neg, map_one]

theorem jacobiNormalization_sq {m : ℕ} (hsq : Squarefree m) : jacobiNormalization m ^ 2 = 1 := by
  rw [jacobiNormalization, ← Finset.prod_pow]
  have h (p : PrimeFactor m) :
      quadraticChar (ZMod p.val) (((m / p.val : ℕ) : ZMod p.val)) ^ 2 = 1 := by
    have hc : (m / p.val).Coprime p.val := by
      simpa only [Nat.gcd_eq_right (Nat.dvd_of_mem_primeFactors p.property)] using
        (Nat.coprime_div_gcd_of_squarefree hsq (n := p.val))
    have hu := (ZMod.isUnit_iff_coprime (m / p.val) p.val).mpr hc
    exact quadraticChar_sq_one hu.ne_zero
  simp only [h, Finset.prod_const_one]

/-- The exact global sign relating additive CRT coordinates to the usual
product of quadratic characters of the residues. -/
theorem jacobiCharacter_eq_factorCharacter {m : ℕ} (hsq : Squarefree m) (j : ZMod m) :
    jacobiCharacter m j = jacobiNormalization m * factorCharacter hsq j := by
  have heq : weightedCRT m ((weightedCRTEquiv hsq).symm j) = j :=
    (weightedCRTEquiv hsq).apply_symm_apply j
  have hp (p : PrimeFactor m) :
      ZMod.castHom (Nat.dvd_of_mem_primeFactors p.property) (ZMod p.val) j =
        ((m / p.val : ℕ) : ZMod p.val) * (weightedCRTEquiv hsq).symm j p := by
    calc
      _ = ZMod.castHom (Nat.dvd_of_mem_primeFactors p.property) (ZMod p.val)
          (weightedCRT m ((weightedCRTEquiv hsq).symm j)) := congrArg _ heq.symm
      _ = _ := weightedCRT_projection _ p
  simp only [jacobiCharacter, hp, map_mul, Finset.prod_mul_distrib]
  rfl

def jacobiGaussPolynomial (m : ℕ) : Polynomial ℤ :=
  Polynomial.C (jacobiNormalization m) * compositeGaussPolynomial m

/-- The normalized polynomial is precisely the Fourier transform of the
manuscript's product of quadratic residue characters. -/
theorem jacobiCharacter_fourier {m : ℕ} [NeZero m] (hsq : Squarefree m)
    {S : Type*} [CommRing S] (U : S) (hU : U ^ m = 1) :
    ∑ j : ZMod m, (jacobiCharacter m j : S) * U ^ j.val =
      (jacobiGaussPolynomial m).eval₂ (Int.castRingHom S) U := by
  simp only [jacobiCharacter_eq_factorCharacter hsq, Int.cast_mul, mul_assoc,
    ← Finset.mul_sum, factorCharacter_fourier hsq U hU]
  simp only [jacobiGaussPolynomial, Polynomial.eval₂_mul, Polynomial.eval₂_C, Int.coe_castRingHom]

/-- The square congruence for the exact Jacobi Gauss polynomial. -/
theorem jacobiGaussPolynomial_sq_congruence {m : ℕ} (hm : 1 < m)
    (hodd : Odd m) (hsq : Squarefree m) :
    Polynomial.cyclotomic m ℤ ∣ jacobiGaussPolynomial m ^ 2 -
      Polynomial.C (compositeGaussSign m * (m : ℤ)) := by
  have hC : Polynomial.C (jacobiNormalization m) ^ 2 = (1 : Polynomial ℤ) := by
    rw [← Polynomial.C_pow, jacobiNormalization_sq hsq, Polynomial.C_1]
  rw [jacobiGaussPolynomial, mul_pow, hC, one_mul]
  exact compositeGaussPolynomial_sq_congruence hm hodd hsq

end

end DleenMath.LatticeSkewness
