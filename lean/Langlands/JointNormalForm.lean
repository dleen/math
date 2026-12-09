import Mathlib.Algebra.MvPolynomial.Equiv
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Tactic

open MvPolynomial Polynomial

namespace Langlands.JointNormalForm

variable {ι K A : Type*} [Field K]

/-- A row may be unconstrained, or carry a univariate local equation. -/
noncomputable def reducedPower (M : ι → Option (Polynomial K)) (i : ι) (n : ℕ) : Polynomial K :=
  match M i with
  | none => Polynomial.X ^ n
  | some q => (Polynomial.X ^ n) %ₘ q

/-- Replace each power in each monomial by its row's univariate remainder. -/
noncomputable def normalForm [Fintype ι] (M : ι → Option (Polynomial K))
    (P : MvPolynomial ι K) : MvPolynomial ι K :=
  ∑ e ∈ P.support, MvPolynomial.C (P.coeff e) *
    ∏ i, (reducedPower M i (e i)).toMvPolynomial i

/-- Each reduced power has its original value at a root of the row equation. -/
theorem aeval_reducedPower [CommRing A] [Algebra K A] (M : ι → Option (Polynomial K))
    (v : ι → A)
    (hroot : ∀ i q, M i = some q → Polynomial.aeval (v i) q = 0)
    (i : ι) (n : ℕ) : Polynomial.aeval (v i) (reducedPower M i n) = (v i) ^ n := by
  cases hM : M i with
  | none => simp [reducedPower, hM]
  | some q =>
    simp only [reducedPower, hM]
    rw [Polynomial.aeval_modByMonic_eq_self_of_root (hroot i q hM)]
    simp

/-- Normalization preserves every evaluation satisfying the local equations. -/
theorem aeval_normalForm [Fintype ι] [CommRing A] [Algebra K A] (M : ι → Option (Polynomial K))
    (v : ι → A)
    (hroot : ∀ i q, M i = some q → Polynomial.aeval (v i) q = 0)
    (P : MvPolynomial ι K) :
    MvPolynomial.aeval v (normalForm M P) = MvPolynomial.aeval v P := by
  classical
  change _ = MvPolynomial.eval₂ (algebraMap K A) v P
  rw [MvPolynomial.eval₂_eq']
  simp only [normalForm, map_sum, map_mul, MvPolynomial.aeval_C, map_prod,
    MvPolynomial.aeval_toMvPolynomial, aeval_reducedPower M v hroot]

private theorem degreeOf_toMvPolynomial_le [DecidableEq ι] (p : Polynomial K) (i j : ι) :
    (p.toMvPolynomial j).degreeOf i ≤ if i = j then p.natDegree else 0 := by
  classical
  have hsum : p.toMvPolynomial j =
      ∑ n ∈ Finset.range (p.natDegree + 1),
        (Polynomial.monomial n (p.coeff n)).toMvPolynomial j := by
    conv_lhs => rw [p.as_sum_range]
    rw [map_sum]
  rw [hsum]
  apply (MvPolynomial.degreeOf_sum_le i _ _).trans
  apply Finset.sup_le
  intro n hn
  have hn' : n ≤ p.natDegree := by
    have h := Finset.mem_range.mp hn
    omega
  have hm : (Polynomial.monomial n (p.coeff n)).toMvPolynomial j =
      MvPolynomial.C (p.coeff n) * (MvPolynomial.X j : MvPolynomial ι K) ^ n := by
    rw [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow]
    simp
  rw [hm]
  apply (MvPolynomial.degreeOf_C_mul_le _ i _).trans
  apply (MvPolynomial.degreeOf_pow_le i _ n).trans
  rw [MvPolynomial.degreeOf_X]
  by_cases h : i = j
  · simp [h, hn']
  · simp [h]

private theorem degreeOf_normalTerm_le [Fintype ι] (M : ι → Option (Polynomial K))
    (e : ι →₀ ℕ) (c : K) (i : ι) :
    (MvPolynomial.C c * ∏ j, (reducedPower M j (e j)).toMvPolynomial j).degreeOf i ≤
      (reducedPower M i (e i)).natDegree := by
  classical
  apply (MvPolynomial.degreeOf_C_mul_le _ i c).trans
  apply (MvPolynomial.degreeOf_prod_le i Finset.univ _).trans
  have hs : (∑ j, ((reducedPower M j (e j)).toMvPolynomial j).degreeOf i) ≤
      ∑ j, if i = j then (reducedPower M j (e j)).natDegree else 0 := by
    apply Finset.sum_le_sum
    intro j _
    exact degreeOf_toMvPolynomial_le _ i j
  simpa using hs

/-- Every active coordinate of the normal form has exponent smaller than
that row's monic modulus. Free coordinates remain unrestricted. -/
theorem support_normalForm_lt [Fintype ι] (M : ι → Option (Polynomial K))
    (hmonic : ∀ i q, M i = some q → q.Monic)
    (hpositive : ∀ i q, M i = some q → 0 < q.natDegree)
    (P : MvPolynomial ι K) (i : ι) (q : Polynomial K) (hi : M i = some q)
    (e : ι →₀ ℕ) (he : e ∈ (normalForm M P).support) : e i < q.natDegree := by
  classical
  have hq1 : q ≠ 1 := by
    intro h
    have hp := hpositive i q hi
    simp [h] at hp
  have hrem (n : ℕ) : (reducedPower M i n).natDegree < q.natDegree := by
    simp only [reducedPower, hi]
    exact Polynomial.natDegree_modByMonic_lt _ (hmonic i q hi) hq1
  have hbound : (normalForm M P).degreeOf i < q.natDegree := by
    unfold normalForm
    apply lt_of_le_of_lt (MvPolynomial.degreeOf_sum_le i P.support _)
    apply (Finset.sup_lt_iff (hpositive i q hi)).mpr
    intro d _
    exact (degreeOf_normalTerm_le M d (P.coeff d) i).trans_lt (hrem (d i))
  exact (MvPolynomial.le_degreeOf_of_mem_support i he).trans_lt hbound

end Langlands.JointNormalForm
