import DleenMath.LatticeSkewness.CompositeGauss

/-!
# Additive CRT coordinates for the composite Gauss representative

The coordinate map is `t ↦ ∑ (m/p)t_p`. Squarefreeness makes it bijective.
Its Fourier weights factor into the prime Gauss polynomial weights.
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

def weightedCRT (m : ℕ) (t : (p : PrimeFactor m) → ZMod p.val) : ZMod m :=
  ∑ p : PrimeFactor m, (m / p.val : ℕ) * ((t p).val : ZMod m)

private theorem prime_div_cofactor {m : ℕ} (p q : PrimeFactor m) (hpq : p ≠ q) :
    p.val ∣ m / q.val := by
  have hp := Nat.prime_of_mem_primeFactors p.property
  have hq := Nat.prime_of_mem_primeFactors q.property
  have hprod : m / q.val * q.val = m := Nat.div_mul_cancel (Nat.dvd_of_mem_primeFactors q.property)
  have hd : p.val ∣ m / q.val * q.val := hprod.symm ▸ Nat.dvd_of_mem_primeFactors p.property
  rcases hp.dvd_mul.mp hd with h | h
  · exact h
  · exact (hpq (Subtype.ext ((Nat.prime_dvd_prime_iff_eq hp hq).mp h))).elim

theorem weightedCRT_projection {m : ℕ} (t : (p : PrimeFactor m) → ZMod p.val)
    (p : PrimeFactor m) :
    ZMod.castHom (Nat.dvd_of_mem_primeFactors p.property) (ZMod p.val) (weightedCRT m t) =
      (m / p.val : ℕ) * t p := by
  classical
  simp only [weightedCRT, map_sum, map_mul, map_natCast]
  rw [Finset.sum_eq_single p]
  · simp
  · intro q _ hqp
    have hz : ((m / q.val : ℕ) : ZMod p.val) = 0 := by
      exact (ZMod.natCast_eq_zero_iff _ _).mpr (prime_div_cofactor p q hqp.symm)
    rw [hz, zero_mul]
  · simp

theorem weightedCRT_bijective {m : ℕ} (hsq : Squarefree m) : Function.Bijective (weightedCRT m) := by
  classical
  let : NeZero m := ⟨hsq.ne_zero⟩
  have hinj : Function.Injective (weightedCRT m) := by
    intro a b hab
    funext p
    have h := congrArg (ZMod.castHom (Nat.dvd_of_mem_primeFactors p.property) (ZMod p.val)) hab
    rw [weightedCRT_projection, weightedCRT_projection] at h
    have hc : (m / p.val).Coprime p.val := by
      simpa only [Nat.gcd_eq_right (Nat.dvd_of_mem_primeFactors p.property)] using
        (Nat.coprime_div_gcd_of_squarefree hsq (n := p.val))
    have hu : IsUnit ((m / p.val : ℕ) : ZMod p.val) := (ZMod.isUnit_iff_coprime _ _).mpr hc
    exact mul_left_cancel₀ hu.ne_zero h
  apply (Fintype.bijective_iff_injective_and_card (weightedCRT m)).mpr
  refine ⟨hinj, ?_⟩
  simp only [Fintype.card_pi, ZMod.card]
  exact (Finset.prod_coe_sort m.primeFactors (fun p : ℕ => p)).trans
    (Nat.prod_primeFactors_of_squarefree hsq)

def weightedCRTEquiv {m : ℕ} (hsq : Squarefree m) :
    ((p : PrimeFactor m) → ZMod p.val) ≃ ZMod m :=
  Equiv.ofBijective (weightedCRT m) (weightedCRT_bijective hsq)

private theorem addChar_sum {A S ι : Type*} [AddCommMonoid A] [CommMonoid S]
    (χ : AddChar A S) (s : Finset ι) (f : ι → A) :
    χ (∑ i ∈ s, f i) = ∏ i ∈ s, χ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih => simp [hi, χ.map_add_eq_mul, ih]

theorem weightedCRT_character {m : ℕ} [NeZero m] {S : Type*} [CommRing S]
    (U : S) (hU : U ^ m = 1) (t : (p : PrimeFactor m) → ZMod p.val) :
    U ^ (weightedCRT m t).val = ∏ p : PrimeFactor m, (U ^ (m / p.val)) ^ (t p).val := by
  let χ := AddChar.zmodChar m hU
  change χ (weightedCRT m t) = _
  rw [weightedCRT, addChar_sum]
  apply Finset.prod_congr rfl
  intro p _
  rw [← Nat.cast_mul, AddChar.zmodChar_apply', pow_mul]

/-- A tensor Fourier transform in additive CRT coordinates. -/
theorem weightedCRT_fourier {m : ℕ} [NeZero m] (hsq : Squarefree m) {S : Type*} [CommRing S]
    (U : S) (hU : U ^ m = 1) (f : (p : PrimeFactor m) → ZMod p.val → ℤ) :
    ∑ j : ZMod m, (∏ p : PrimeFactor m, (f p ((weightedCRTEquiv hsq).symm j p) : S)) * U ^ j.val =
      ∏ p : PrimeFactor m, ∑ t : ZMod p.val, (f p t : S) * (U ^ (m / p.val)) ^ t.val := by
  classical
  let : NeZero m := ⟨hsq.ne_zero⟩
  rw [Fintype.prod_sum]
  apply (Fintype.sum_equiv (weightedCRTEquiv hsq).symm _ _ ?_)
  intro j
  rw [Finset.prod_mul_distrib]
  congr 1
  have h := weightedCRT_character U hU ((weightedCRTEquiv hsq).symm j)
  have heq : weightedCRT m ((weightedCRTEquiv hsq).symm j) = j :=
    (weightedCRTEquiv hsq).apply_symm_apply j
  rwa [heq] at h

def factorCharacter {m : ℕ} (hsq : Squarefree m) (j : ZMod m) : ℤ :=
  ∏ p : PrimeFactor m, quadraticChar (ZMod p.val) ((weightedCRTEquiv hsq).symm j p)

/-- The factorized composite Gauss polynomial is the Fourier transform of an
actual integer-valued sequence on the cyclic modulus. -/
theorem factorCharacter_fourier {m : ℕ} [NeZero m] (hsq : Squarefree m) {S : Type*} [CommRing S]
    (U : S) (hU : U ^ m = 1) :
    ∑ j : ZMod m, (factorCharacter hsq j : S) * U ^ j.val =
      (compositeGaussPolynomial m).eval₂ (Int.castRingHom S) U := by
  have h := weightedCRT_fourier hsq U hU (fun p t => quadraticChar (ZMod p.val) t)
  simp only [factorCharacter, Int.cast_prod]
  rw [h]
  simp only [compositeGaussPolynomial, primeGaussPolynomial, Polynomial.eval₂_comp,
    Polynomial.eval₂_finsetProd, Polynomial.eval₂_finsetSum, Polynomial.eval₂_pow,
    Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, Int.coe_castRingHom]

end

end DleenMath.LatticeSkewness
