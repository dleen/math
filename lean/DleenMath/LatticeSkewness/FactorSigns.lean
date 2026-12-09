import DleenMath.LatticeSkewness.WeightedCRT

/-!
# The actual cyclic sign and zero-filling sequences

Their Fourier transforms are the composite integral polynomials. In
particular the product-of-primes representative is attached to a genuine
cyclic sequence, rather than just a formal algebraic value.
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

def factorUnitIndicator {m : ℕ} (hsq : Squarefree m) (j : ZMod m) : ℤ :=
  ∏ p : PrimeFactor m, if (weightedCRTEquiv hsq).symm j p = 0 then 0 else 1

def factorNonunitIndicator {m : ℕ} (hsq : Squarefree m) (j : ZMod m) : ℤ :=
  1 - factorUnitIndicator hsq j

theorem factor_zero_values {m : ℕ} (hm : 1 < m) (hsq : Squarefree m) :
    factorCharacter hsq 0 = 0 ∧ factorNonunitIndicator hsq 0 = 1 := by
  classical
  have hzero : (weightedCRTEquiv hsq).symm 0 = 0 := by
    apply (weightedCRTEquiv hsq).injective
    rw [Equiv.apply_symm_apply]
    change 0 = weightedCRT m 0
    simp [weightedCRT]
  obtain ⟨p, hp⟩ := Nat.nonempty_primeFactors.mpr hm
  let P : PrimeFactor m := ⟨p, hp⟩
  have hc : factorCharacter hsq 0 = 0 := by
    unfold factorCharacter
    exact Finset.prod_eq_zero (Finset.mem_univ P) (by simp [hzero])
  have hu : factorUnitIndicator hsq 0 = 0 := by
    unfold factorUnitIndicator
    exact Finset.prod_eq_zero (Finset.mem_univ P) (by simp [hzero])
  exact ⟨hc, by simp [factorNonunitIndicator, hu]⟩

/-- Filling a zero character entry gives a sign, and only zero entries are filled. -/
theorem factor_sign_cases {m : ℕ} (hsq : Squarefree m) (j : ZMod m) :
    (factorCharacter hsq j = 0 ∧ factorNonunitIndicator hsq j = 1) ∨
      ((factorCharacter hsq j = 1 ∨ factorCharacter hsq j = -1) ∧ factorNonunitIndicator hsq j = 0) := by
  classical
  by_cases ht : ∃ p : PrimeFactor m, (weightedCRTEquiv hsq).symm j p = 0
  · obtain ⟨p, hp⟩ := ht
    have hc : factorCharacter hsq j = 0 := by
      unfold factorCharacter
      exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp [hp])
    have hu : factorUnitIndicator hsq j = 0 := by
      unfold factorUnitIndicator
      exact Finset.prod_eq_zero (Finset.mem_univ p) (by simp [hp])
    exact Or.inl ⟨hc, by simp [factorNonunitIndicator, hu]⟩
  · push Not at ht
    have hu : factorUnitIndicator hsq j = 1 := by simp [factorUnitIndicator, ht]
    have hc : factorCharacter hsq j ^ 2 = 1 := by
      rw [factorCharacter, ← Finset.prod_pow]
      have h (p : PrimeFactor m) :
          quadraticChar (ZMod p.val) ((weightedCRTEquiv hsq).symm j p) ^ 2 = 1 :=
        quadraticChar_sq_one (ht p)
      simp only [h, Finset.prod_const_one]
    exact Or.inr ⟨sq_eq_one_iff.mp hc, by simp [factorNonunitIndicator, hu]⟩

/-- The full-period sum over residue representatives is the geometric sum. -/
theorem zmod_geometric_sum (m : ℕ) [NeZero m] {S : Type*} [CommRing S] (U : S) :
    ∑ t : ZMod m, U ^ t.val = geometricSum m U := by
  calc
    _ = ∑ i : Fin m, U ^ ((ZMod.finEquiv m) i).val :=
      (Fintype.sum_equiv (ZMod.finEquiv m).toEquiv
        (fun i : Fin m => U ^ ((ZMod.finEquiv m) i).val)
        (fun t : ZMod m => U ^ t.val) (fun _ => rfl)).symm
    _ = ∑ i : Fin m, U ^ i.val := by
      apply Finset.sum_congr rfl
      intro i _
      congr 1
      cases m with
      | zero => exact Fin.elim0 i
      | succ m => rfl
    _ = geometricSum m U := by rw [Fin.sum_univ_eq_sum_range]; rfl

private theorem nonzero_zmod_sum (m : ℕ) [NeZero m] {S : Type*} [CommRing S] (U : S) :
    ∑ t : ZMod m, (if t = 0 then (0 : S) else 1) * U ^ t.val = geometricSum m U - 1 := by
  classical
  calc
    _ = ∑ t : ZMod m, (U ^ t.val - if t = 0 then 1 else 0) := by
      apply Finset.sum_congr rfl
      intro t _
      by_cases ht : t = 0 <;> simp [ht]
    _ = (∑ t : ZMod m, U ^ t.val) - 1 := by rw [Finset.sum_sub_distrib]; simp
    _ = _ := by rw [zmod_geometric_sum]

/-- The zero-filling sequence has exactly the nonunit polynomial transform. -/
theorem factorNonunitIndicator_fourier {m : ℕ} [NeZero m] (hsq : Squarefree m)
    {S : Type*} [CommRing S] (U : S) (hU : U ^ m = 1) :
    ∑ j : ZMod m, (factorNonunitIndicator hsq j : S) * U ^ j.val =
      (compositeNonunitPolynomial m).eval₂ (Int.castRingHom S) U := by
  classical
  have ht := weightedCRT_fourier hsq U hU
    (fun p t => if t = 0 then (0 : ℤ) else 1)
  simp only [Int.cast_ite, Int.cast_zero, Int.cast_one] at ht
  simp_rw [nonzero_zmod_sum] at ht
  have hu : ∑ j : ZMod m, (factorUnitIndicator hsq j : S) * U ^ j.val =
      ∏ p : PrimeFactor m, (geometricSum p.val (U ^ (m / p.val)) - 1) := by
    simpa only [factorUnitIndicator, Int.cast_prod, Int.cast_ite, Int.cast_zero, Int.cast_one] using ht
  simp only [factorNonunitIndicator, Int.cast_sub, Int.cast_one, sub_mul, one_mul,
    Finset.sum_sub_distrib]
  rw [zmod_geometric_sum, hu]
  simp only [compositeNonunitPolynomial, geometricPolynomial, geometricSum,
    Polynomial.eval₂_sub, Polynomial.eval₂_finsetProd, Polynomial.eval₂_comp,
    Polynomial.eval₂_finsetSum, Polynomial.eval₂_pow, Polynomial.eval₂_X, Polynomial.eval₂_one]

end

end DleenMath.LatticeSkewness
