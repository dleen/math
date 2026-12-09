import DleenMath.LatticeSkewness.FourClassFilter

/-!
# Nonvanishing of all prime four-class frequencies

This is the spectral input for the clean cyclic block in Section 5.
-/

namespace DleenMath.LatticeSkewness

noncomputable section

private abbrev primeFactorUnique (p : ℕ) [Fact p.Prime] : Unique (PrimeFactor p) where
  default := ⟨p, (Fact.out : p.Prime).mem_primeFactors_self⟩
  uniq q := by
    apply Subtype.ext
    have hq := q.property
    simpa only [(Fact.out : p.Prime).primeFactors, Finset.mem_singleton] using hq

theorem compositeGaussPolynomial_prime (p : ℕ) [Fact p.Prime] :
    compositeGaussPolynomial p = primeGaussPolynomial p := by
  let := primeFactorUnique p
  rw [compositeGaussPolynomial, Fintype.prod_unique]
  change (primeGaussPolynomial p).comp (Polynomial.X ^ (p / p)) = primeGaussPolynomial p
  simp only [Nat.div_self (Fact.out : p.Prime).pos, pow_one, Polynomial.comp_X]

theorem compositeNonunitPolynomial_prime (p : ℕ) [Fact p.Prime] :
    compositeNonunitPolynomial p = 1 := by
  let := primeFactorUnique p
  rw [compositeNonunitPolynomial, Fintype.prod_unique]
  change geometricPolynomial p - ((geometricPolynomial p).comp (Polynomial.X ^ (p / p)) - 1) = 1
  simp only [Nat.div_self (Fact.out : p.Prime).pos, pow_one, Polynomial.comp_X]
  ring

theorem compositeGaussValue_prime (p : ℕ) [Fact p.Prime] (U : ℂ) :
    compositeGaussValue p U = primeGaussSum p U := by
  rw [compositeGaussValue, compositeGaussPolynomial_prime]
  rw [show Int.castRingHom ℂ = algebraMap ℤ ℂ from Subsingleton.elim _ _]
  simpa only [Polynomial.aeval_def] using primeGaussPolynomial_aeval p U

private theorem primeGaussValue_one (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) :
    compositeGaussValue p (1 : ℂ) = 0 := by
  rw [compositeGaussValue_prime]
  have h := quadraticChar_sum_zero (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  simp only [primeGaussSum, one_pow, mul_one]
  exact_mod_cast h

/-- Every frequency of the prime four-class reference is present. -/
theorem prime_fourClass_transform_ne_zero (p : ℕ) [Fact p.Prime] (hp : p ≠ 2)
    (U V : ℂ) (hU : U ^ p = 1) (hV : V ^ 4 = 1) :
    fourClassTransform U V (compositeGaussValue p U) (compositeNonunitValue p U) ((p + 1) / 2) ≠ 0 := by
  have hp' : p.Prime := Fact.out
  have hVnorm : ‖V‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hV (by decide)
  have hUnorm : ‖U‖ = 1 := Complex.norm_eq_one_of_pow_eq_one hU hp'.ne_zero
  have hVV : V ^ 2 = 1 ∨ V ^ 2 = -1 := by
    apply sq_eq_one_iff.mp
    rw [← pow_mul]
    exact hV
  have hZ : compositeNonunitValue p U = 1 := by
    rw [compositeNonunitValue, compositeNonunitPolynomial_prime]
    simp
  by_cases hUone : U = 1
  · subst U
    have hG := primeGaussValue_one p hp
    rcases hVV with hv | hv
    · rw [fourClassTransform_even hv, hG, hZ]
      simpa using mul_ne_zero (by norm_num : (2 : ℂ) ≠ 0)
        (norm_ne_zero_iff.mp (by rw [hVnorm]; norm_num))
    · rw [fourClassTransform_odd hv, hG, hZ]
      norm_num
  · have hprim : IsPrimitiveRoot U p :=
      isPrimitiveRoot_of_mem_nthRootsFinset hp'
        ((Polynomial.mem_nthRootsFinset hp'.pos 1).mpr hU) hUone
    have hGsq := primeGaussSum_sq p hp hprim
    rw [← compositeGaussValue_prime] at hGsq
    have hnorm : ‖compositeGaussValue p U‖ ^ 2 = (p : ℝ) := by
      have h := congrArg norm hGsq
      rcases quadraticChar_dichotomy (show (-1 : ZMod p) ≠ 0 by exact neg_ne_zero.mpr one_ne_zero) with hχ | hχ
      · simpa [norm_pow, norm_mul, hχ] using h
      · simpa [norm_pow, norm_mul, hχ] using h
    intro hzero
    have hpReal : (1 : ℝ) < p := by exact_mod_cast hp'.one_lt
    rcases hVV with hv | hv
    · rw [fourClassTransform_even hv, hZ] at hzero
      have hz : compositeGaussValue p U + V * U ^ ((p + 1) / 2) = 0 := by
        simpa only [mul_one] using (mul_eq_zero.mp hzero).resolve_left (by norm_num : (2 : ℂ) ≠ 0)
      have hg := congrArg norm (eq_neg_of_add_eq_zero_left hz)
      simp only [norm_neg, norm_mul, norm_pow, hVnorm, hUnorm, one_pow, mul_one] at hg
      nlinarith
    · rw [fourClassTransform_odd hv, hZ] at hzero
      have hz : (1 : ℂ) + V * U ^ ((p + 1) / 2) * compositeGaussValue p U = 0 :=
        (mul_eq_zero.mp hzero).resolve_left (by norm_num : (2 : ℂ) ≠ 0)
      have hg := congrArg norm (eq_neg_of_add_eq_zero_right hz)
      simp only [norm_neg, norm_mul, norm_pow, hVnorm, hUnorm, one_pow, one_mul, norm_one] at hg
      nlinarith

end

end DleenMath.LatticeSkewness
