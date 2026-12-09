import DleenMath.LatticeSkewness.PrimeSpectrum

/-!
# Nonvanishing of the full squarefree four-class spectrum
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

theorem compositeGaussValue_product (m : ℕ) (U : ℂ) :
    compositeGaussValue m U = ∏ p : PrimeFactor m, primeGaussSum p.val (U ^ (m / p.val)) := by
  unfold compositeGaussValue
  rw [show Int.castRingHom ℂ = algebraMap ℤ ℂ from Subsingleton.elim _ _]
  change Polynomial.aeval U (compositeGaussPolynomial m) = _
  simp [compositeGaussPolynomial, Polynomial.aeval_comp, primeGaussPolynomial_aeval]

theorem compositeNonunitValue_product {S : Type*} [CommRing S] (m : ℕ) (U : S) :
    compositeNonunitValue m U = geometricSum m U -
      ∏ p : PrimeFactor m, (geometricSum p.val (U ^ (m / p.val)) - 1) := by
  simp only [compositeNonunitValue, compositeNonunitPolynomial, geometricPolynomial, geometricSum,
    Polynomial.eval₂_sub, Polynomial.eval₂_finsetProd, Polynomial.eval₂_comp,
    Polynomial.eval₂_finsetSum, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one]

private theorem primeGaussSum_one (p : ℕ) [Fact p.Prime] (hp : p ≠ 2) : primeGaussSum p 1 = 0 := by
  have h := quadraticChar_sum_zero (F := ZMod p) (by rwa [ZMod.ringChar_zmod_n])
  simp only [primeGaussSum, one_pow, mul_one]
  exact_mod_cast h

theorem compositeGaussValue_zero_of_imprimitive {m : ℕ} (hm : 1 < m) (hodd : Odd m)
    (U : ℂ) (hU : U ^ m = 1) (hprim : ¬IsPrimitiveRoot U m) : compositeGaussValue m U = 0 := by
  classical
  have hex : ∃ p : PrimeFactor m, U ^ (m / p.val) = 1 := by
    by_contra h
    push Not at h
    have horder : orderOf U = m := orderOf_eq_of_pow_and_pow_div_prime hU
      (fun p hp hd => h ⟨p, hp.mem_primeFactors hd (by omega)⟩)
    apply hprim
    rw [← horder]
    exact IsPrimitiveRoot.orderOf U
  obtain ⟨p, hp⟩ := hex
  rw [compositeGaussValue_product]
  apply Finset.prod_eq_zero (Finset.mem_univ p)
  rw [hp]
  exact primeGaussSum_one p.val (hodd.ne_two_of_dvd_nat (Nat.dvd_of_mem_primeFactors p.property))

private theorem geometricSum_zero {m : ℕ} (U : ℂ) (hU : U ^ m = 1) (hne : U ≠ 1) :
    geometricSum m U = 0 := by
  have h : geometricSum m U * (U - 1) = 0 := by rw [geometricSum, geom_sum_mul, hU, sub_self]
  exact (mul_eq_zero.mp h).resolve_right (sub_ne_zero.mpr hne)

theorem compositeNonunitValue_ne_zero {m : ℕ} (hm : 1 < m) (hsq : Squarefree m)
    (U : ℂ) (hU : U ^ m = 1) : compositeNonunitValue m U ≠ 0 := by
  classical
  let : NeZero m := ⟨by omega⟩
  by_cases hone : U = 1
  · subst U
    have hnonneg (j : ZMod m) : 0 ≤ factorNonunitIndicator hsq j := by
      rcases factor_sign_cases hsq j with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    have hsumInt : (1 : ℤ) ≤ ∑ j : ZMod m, factorNonunitIndicator hsq j := by
      have h := Finset.single_le_sum (fun j _ => hnonneg j) (Finset.mem_univ (0 : ZMod m))
      rwa [(factor_zero_values hm hsq).2] at h
    have hFT := factorNonunitIndicator_fourier hsq (1 : ℂ) (by simp)
    simp only [one_pow, mul_one] at hFT
    intro hz
    change compositeNonunitValue m 1 = 0 at hz
    have hcast : ((∑ j : ZMod m, factorNonunitIndicator hsq j : ℤ) : ℂ) = 0 := by
      simpa only [Int.cast_sum] using hFT.trans hz
    have hint : (∑ j : ZMod m, factorNonunitIndicator hsq j : ℤ) = 0 := by exact_mod_cast hcast
    omega
  · rw [compositeNonunitValue_product, geometricSum_zero U hU hone, zero_sub]
    apply neg_ne_zero.mpr
    apply Finset.prod_ne_zero_iff.mpr
    intro p _
    have hp : p.val.Prime := Nat.prime_of_mem_primeFactors p.property
    have hUp : (U ^ (m / p.val)) ^ p.val = 1 := by
      rw [← pow_mul, Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors p.property)]
      exact hU
    by_cases hW : U ^ (m / p.val) = 1
    · rw [hW]
      simp only [geometricSum, one_pow, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
      apply sub_ne_zero.mpr
      exact_mod_cast hp.ne_one
    · have hpzero := geometricSum_zero _ hUp hW
      rw [hpzero]
      norm_num

private theorem fourClassTransform_ne_zero_of_norm (U V G Z : ℂ) (s : ℕ)
    (hU : ‖U‖ = 1) (hV : V ^ 4 = 1) (hZ : ‖Z‖ = 1) (hG : 1 < ‖G‖ ^ 2) :
    fourClassTransform U V G Z s ≠ 0 := by
  have hVnorm := Complex.norm_eq_one_of_pow_eq_one hV (by decide)
  have hVV : V ^ 2 = 1 ∨ V ^ 2 = -1 := by apply sq_eq_one_iff.mp; rw [← pow_mul]; exact hV
  intro hz
  rcases hVV with hv | hv
  · rw [fourClassTransform_even hv] at hz
    have hsum : G + V * U ^ s * Z = 0 := (mul_eq_zero.mp hz).resolve_left (by norm_num : (2 : ℂ) ≠ 0)
    have hn := congrArg norm (eq_neg_of_add_eq_zero_left hsum)
    simp only [norm_neg, norm_mul, norm_pow, hU, hVnorm, hZ, one_pow, one_mul] at hn
    nlinarith
  · rw [fourClassTransform_odd hv] at hz
    have hsum : Z + V * U ^ s * G = 0 := (mul_eq_zero.mp hz).resolve_left (by norm_num : (2 : ℂ) ≠ 0)
    have hn := congrArg norm (eq_neg_of_add_eq_zero_left hsum)
    simp only [norm_neg, norm_mul, norm_pow, hU, hVnorm, hZ, one_pow, one_mul] at hn
    nlinarith

/-- All `4m` frequencies of the unmarked squarefree reference occur. -/
theorem composite_fourClass_transform_ne_zero {m : ℕ} (hm : 1 < m) (hodd : Odd m) (hsq : Squarefree m)
    (U V : ℂ) (hU : U ^ m = 1) (hV : V ^ 4 = 1) :
    fourClassTransform U V (compositeGaussValue m U) (compositeNonunitValue m U) ((m + 1) / 2) ≠ 0 := by
  have hUnorm := Complex.norm_eq_one_of_pow_eq_one hU (by omega : m ≠ 0)
  by_cases hprim : IsPrimitiveRoot U m
  · have hGsq := compositeGaussPolynomial_sq_aeval hm hodd hsq hprim
    have hGsq' : compositeGaussValue m U ^ 2 = (compositeGaussSign m : ℂ) * m := by
      simpa [compositeGaussValue, Polynomial.aeval_def] using hGsq
    have hnorm : ‖compositeGaussValue m U‖ ^ 2 = (m : ℝ) := by
      have h := congrArg norm hGsq'
      rcases compositeGaussSign_eq_one_or_neg_one m with hχ | hχ <;> simpa [norm_pow, norm_mul, hχ] using h
    have hZeq := compositeNonunitPolynomial_aeval hm hprim
    have hZ : ‖compositeNonunitValue m U‖ = 1 := by
      have heq : compositeNonunitValue m U = (nonunitTransformSign m : ℂ) := by
        simpa [compositeNonunitValue, Polynomial.aeval_def] using hZeq
      rw [heq]
      simp [nonunitTransformSign]
    apply fourClassTransform_ne_zero_of_norm U V _ _ _ hUnorm hV hZ
    rw [hnorm]
    exact_mod_cast hm
  · have hG := compositeGaussValue_zero_of_imprimitive hm hodd U hU hprim
    have hZ := compositeNonunitValue_ne_zero hm hsq U hU
    have hUne : U ≠ 0 := norm_ne_zero_iff.mp (by rw [hUnorm]; norm_num)
    have hVne : V ≠ 0 := by intro h; rw [h] at hV; norm_num at hV
    have hVV : V ^ 2 = 1 ∨ V ^ 2 = -1 := by apply sq_eq_one_iff.mp; rw [← pow_mul]; exact hV
    rcases hVV with hv | hv
    · rw [fourClassTransform_even hv, hG, zero_add]
      exact mul_ne_zero (by norm_num) (mul_ne_zero (mul_ne_zero hVne (pow_ne_zero _ hUne)) hZ)
    · rw [fourClassTransform_odd hv, hG, mul_zero, add_zero]
      exact mul_ne_zero (by norm_num) hZ

end

end DleenMath.LatticeSkewness
