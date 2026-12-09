import Mathlib.Algebra.MvPolynomial.Monad
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.Tactic

open MvPolynomial
open scoped MonomialOrder

namespace Langlands.JointShift

variable {σ K L : Type*} [Field K]

/-- Translation sends `P(X)` to `P(X + h)`. -/
noncomputable def shift (h : σ → K) : MvPolynomial σ K →ₐ[K] MvPolynomial σ K :=
  MvPolynomial.bind₁ (fun i => MvPolynomial.X i + MvPolynomial.C (h i))

@[simp] theorem shift_X (h : σ → K) (i : σ) :
    shift h (MvPolynomial.X i) = MvPolynomial.X i + MvPolynomial.C (h i) := by
  simp [shift]

@[simp] theorem shift_C (h : σ → K) (a : K) :
    shift h (MvPolynomial.C a) = MvPolynomial.C a := by
  simp [shift]

/-- Translating by the opposite vector reverses translation. -/
@[simp] theorem shift_neg_shift (h : σ → K) (P : MvPolynomial σ K) :
    shift (-h) (shift h P) = P := by
  simp only [shift, MvPolynomial.bind₁_bind₁, map_add,
    MvPolynomial.bind₁_X_right, MvPolynomial.bind₁_C_right, Pi.neg_apply, map_neg]
  simp

/-- Translation commutes with coefficient maps. -/
theorem map_shift [Field L] (f : K →+* L) (h : σ → K) (P : MvPolynomial σ K) :
    MvPolynomial.map f (shift h P) = shift (fun i => f (h i)) (MvPolynomial.map f P) := by
  simp only [shift, MvPolynomial.map_bind₁, map_add, MvPolynomial.map_X, MvPolynomial.map_C]

/-- Evaluating a translated polynomial shifts the evaluation point. -/
theorem eval_shift [CommRing L] [Algebra K L] (h : σ → K) (v : σ → L)
    (P : MvPolynomial σ K) :
    MvPolynomial.aeval v (shift h P) =
      MvPolynomial.aeval (fun i => v i + algebraMap K L (h i)) P := by
  simp only [shift, MvPolynomial.aeval_bind₁, map_add, MvPolynomial.aeval_X,
    MvPolynomial.aeval_C]

private theorem shift_monomial_degreeOf_le (h : σ → K) (e : σ →₀ ℕ) (c : K) (v : σ) :
    (shift h (MvPolynomial.monomial e c)).degreeOf v ≤ e v := by
  classical
  rw [shift, MvPolynomial.bind₁_monomial]
  have hv (j : σ) : (MvPolynomial.X j + MvPolynomial.C (h j) : MvPolynomial σ K).degreeOf v ≤
      if v = j then 1 else 0 := by
    apply (MvPolynomial.degreeOf_add_le v _ _).trans
    simp only [MvPolynomial.degreeOf_X, MvPolynomial.degreeOf_C, max_zero, le_refl]
  apply (MvPolynomial.degreeOf_C_mul_le _ v c).trans
  apply (MvPolynomial.degreeOf_prod_le v e.support
    (fun j => ((MvPolynomial.X j : MvPolynomial σ K) + MvPolynomial.C (h j)) ^ e j)).trans
  apply (Finset.sum_le_sum (fun j _ => ?_)).trans
    (show (∑ j ∈ e.support, if v = j then e j else 0) ≤ e v from ?_)
  · by_cases hv : v ∈ e.support
    · simp [hv]
    · have hev : e v = 0 := Finsupp.notMem_support_iff.mp hv
      simp [hv, hev]
  · apply (MvPolynomial.degreeOf_pow_le v _ _).trans
    have h := Nat.mul_le_mul_left (e j) (hv j)
    simpa only [mul_ite, mul_one, mul_zero] using h

/-- Every monomial created by shifting a monomial lies componentwise below it. -/
theorem shift_monomial_support_le (h : σ → K) (e k : σ →₀ ℕ) (c : K)
    (hk : k ∈ (shift h (MvPolynomial.monomial e c)).support) : k ≤ e := by
  intro v
  exact (MvPolynomial.le_degreeOf_of_mem_support v hk).trans
    (shift_monomial_degreeOf_le h e c v)

/-- Translation can only introduce monomials below an original monomial. -/
theorem shift_support_le (h : σ → K) (P : MvPolynomial σ K) (k : σ →₀ ℕ)
    (hk : k ∈ (shift h P).support) : ∃ e ∈ P.support, k ≤ e := by
  classical
  have hsum : shift h P = ∑ e ∈ P.support, shift h (MvPolynomial.monomial e (P.coeff e)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [hsum] at hk
  have hh := MvPolynomial.support_sum hk
  simp only [Finset.mem_biUnion] at hh
  obtain ⟨e, he, hk'⟩ := hh
  exact ⟨e, he, shift_monomial_support_le h e k (P.coeff e) hk'⟩

private theorem shift_monomial_coeff_self (h : σ → K) (e : σ →₀ ℕ) (c : K)
    (m : MonomialOrder σ) : (shift h (MvPolynomial.monomial e c)).coeff e = c := by
  classical
  let f : σ → MvPolynomial σ K := fun j => (MvPolynomial.X j + MvPolynomial.C (h j)) ^ e j
  have hdeg : (∑ j ∈ e.support, m.degree (f j)) = e := by
    simp only [f, m.degree_pow, m.degree_X_add_C, Finsupp.smul_single, nsmul_eq_mul, mul_one]
    exact Finsupp.sum_single e
  have hcoeff : (∏ j ∈ e.support, f j).coeff e = 1 := by
    have hh := m.coeff_prod_sum_degree f e.support
    rw [hdeg] at hh
    rw [hh]
    apply Finset.prod_eq_one
    intro j _
    simp only [f, m.leadingCoeff_pow, (m.monic_X_add_C j (h j)).leadingCoeff_eq_one,
      one_pow]
  rw [shift, MvPolynomial.bind₁_monomial, MvPolynomial.coeff_C_mul]
  change c * (∏ j ∈ e.support, f j).coeff e = c
  rw [hcoeff, mul_one]

private theorem coeff_shift_degree (m : MonomialOrder σ) (h : σ → K) (P : MvPolynomial σ K) :
    (shift h P).coeff (m.degree P) = P.coeff (m.degree P) := by
  classical
  by_cases hP : P = 0
  · simp [hP]
  have hsum : shift h P = ∑ e ∈ P.support, shift h (MvPolynomial.monomial e (P.coeff e)) := by
    conv_lhs => rw [P.as_sum]
    rw [map_sum]
  rw [hsum, MvPolynomial.coeff_sum]
  rw [Finset.sum_eq_single (m.degree P)]
  · exact shift_monomial_coeff_self h (m.degree P) (P.coeff (m.degree P)) m
  · intro e he hne
    by_contra hn
    have hk : m.degree P ∈ (shift h (MvPolynomial.monomial e (P.coeff e))).support :=
      MvPolynomial.mem_support_iff.mpr hn
    have hcomp : m.degree P ≤ e := shift_monomial_support_le h e (m.degree P) _ hk
    have horder : m.toSyn (m.degree P) ≤ m.toSyn e := m.toSyn_monotone hcomp
    have heq : e = m.degree P := m.toSyn.injective (le_antisymm (m.le_degree he) horder)
    exact hne heq
  · intro hn
    exact (hn (m.degree_mem_support hP)).elim

/-- Every monomial order has the same leading monomial before and after translation. -/
theorem degree_shift (m : MonomialOrder σ) (h : σ → K) (P : MvPolynomial σ K) :
    m.degree (shift h P) = m.degree P := by
  classical
  by_cases hP : P = 0
  · simp [hP]
  have hle : m.degree (shift h P) ≼[m] m.degree P := by
    apply m.degree_le_iff.mpr
    intro k hk
    obtain ⟨e, he, hke⟩ := shift_support_le h P k hk
    exact le_trans (m.toSyn_monotone hke) (m.le_degree he)
  have hge : m.degree P ≼[m] m.degree (shift h P) := by
    apply m.le_degree
    apply MvPolynomial.mem_support_iff.mpr
    rw [coeff_shift_degree]
    exact m.coeff_degree_ne_zero_iff.mpr hP
  exact m.toSyn.injective (le_antisymm hle hge)

/-- Translation preserves the leading coefficient for every monomial order. -/
theorem leadingCoeff_shift (m : MonomialOrder σ) (h : σ → K) (P : MvPolynomial σ K) :
    m.leadingCoeff (shift h P) = m.leadingCoeff P := by
  rw [MonomialOrder.leadingCoeff, degree_shift, coeff_shift_degree]
  rfl

end Langlands.JointShift
