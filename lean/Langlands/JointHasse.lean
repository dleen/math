import Mathlib.Algebra.MvPolynomial.PDeriv
import Mathlib.RingTheory.MvPolynomial.MonomialOrder
import Mathlib.Algebra.Polynomial.Taylor
import Mathlib.Tactic

/-! Coordinatewise Hasse operators on multivariate polynomials. -/

open MvPolynomial Finsupp
open scoped MonomialOrder

namespace Langlands.JointHasse

variable {σ R : Type*} [CommSemiring R]

/-- The k-th Hasse operator in one named variable. -/
noncomputable def hasse (i : σ) (k : ℕ) : MvPolynomial σ R →ₗ[R] MvPolynomial σ R :=
  (Finsupp.lsum R fun d : σ →₀ ℕ =>
    (Nat.choose (d i) k : R) • (MvPolynomial.monomial (d - Finsupp.single i k) :
      R →ₗ[R] MvPolynomial σ R)) ∘ₗ (AddMonoidAlgebra.coeffLinearEquiv R).toLinearMap

@[simp] theorem hasse_monomial (i : σ) (k : ℕ) (d : σ →₀ ℕ) (a : R) :
    hasse i k (MvPolynomial.monomial d a) =
      MvPolynomial.monomial (d - Finsupp.single i k) (a * (Nat.choose (d i) k : R)) := by
  classical
  simp [hasse, ← LinearMap.map_smul, smul_eq_mul, mul_comm]

/-- Coefficients are read from the monomial displaced by k in coordinate i. -/
theorem coeff_hasse (i : σ) (k : ℕ) (p : MvPolynomial σ R) (d : σ →₀ ℕ) :
    (hasse i k p).coeff d = p.coeff (d + Finsupp.single i k) *
      (Nat.choose (d i + k) k : R) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq, add_mul]
  | monomial n a =>
    rw [hasse_monomial, coeff_monomial, coeff_monomial]
    by_cases h : n = d + Finsupp.single i k
    · simp [h]
    simp only [h, ↓reduceIte, zero_mul]
    by_cases hn : n i < k
    · simp [Nat.choose_eq_zero_of_lt hn]
    apply if_neg
    have hle : Finsupp.single i k ≤ n := by
      intro j
      by_cases hj : j = i
      · subst j; simpa using Nat.le_of_not_gt hn
      · simp [hj]
    rwa [tsub_eq_iff_eq_add_of_le hle]

/-- Every derivative monomial comes from the original exponent shifted up
by `k` in its selected coordinate. -/
theorem source_mem_support (i : σ) (k : ℕ) (p : MvPolynomial σ R)
    (d : σ →₀ ℕ) (hd : d ∈ (hasse i k p).support) :
    d + Finsupp.single i k ∈ p.support := by
  rw [MvPolynomial.mem_support_iff] at hd ⊢
  intro hz
  apply hd
  rw [coeff_hasse, hz, zero_mul]

/-- Positive Hasse order strictly lowers every admissible monomial order. -/
theorem degree_hasse_lt (m : MonomialOrder σ) (i : σ) (k : ℕ)
    (p : MvPolynomial σ R) (hk : 0 < k) (hp : hasse i k p ≠ 0) :
    m.degree (hasse i k p) ≺[m] m.degree p := by
  classical
  let d := m.degree (hasse i k p)
  have hd : d ∈ (hasse i k p).support := m.degree_mem_support hp
  have hsrc := source_mem_support i k p d hd
  have hs : Finsupp.single i k ≠ 0 := by
    intro h
    have hi := congrArg (fun x : σ →₀ ℕ => x i) h
    exact (Nat.ne_of_gt hk) (by simpa using hi)
  have hpos : 0 < m.toSyn (Finsupp.single i k) :=
    m.toSyn_lt_iff_ne_zero.mpr (by simpa using hs)
  have hlt : m.toSyn d < m.toSyn (d + Finsupp.single i k) := by
    rw [map_add]
    exact lt_add_of_pos_right _ hpos
  exact hlt.trans_le (m.le_degree hsrc)

/-- Adjoin a formal increment to one coordinate. -/
noncomputable def increment (i : σ) : MvPolynomial σ R →+* Polynomial (MvPolynomial σ R) := by
  classical
  exact MvPolynomial.eval₂Hom (Polynomial.C.comp MvPolynomial.C)
    (fun j => if j = i then Polynomial.C (MvPolynomial.X j) + Polynomial.X
      else Polynomial.C (MvPolynomial.X j))

private theorem increment_monomial_no_var (i : σ) (d : σ →₀ ℕ) (a : R) (hi : d i = 0) :
    increment i (MvPolynomial.monomial d a) = Polynomial.C (MvPolynomial.monomial d a) := by
  classical
  change MvPolynomial.eval₂ (Polynomial.C.comp MvPolynomial.C)
    (fun j => if j = i then Polynomial.C (MvPolynomial.X j) + Polynomial.X
      else Polynomial.C (MvPolynomial.X j)) (MvPolynomial.monomial d a) = _
  rw [MvPolynomial.eval₂_monomial, MvPolynomial.monomial_eq]
  simp only [RingHom.comp_apply, map_mul, Finsupp.prod, map_prod, map_pow]
  congr 1
  apply Finset.prod_congr rfl
  intro j hj
  have hji : j ≠ i := by
    intro h
    subst j
    exact (Finsupp.mem_support_iff.mp hj) hi
  simp [hji]

/-- Taking the coefficient of the formal increment is the coordinatewise
Hasse operator. -/
theorem coeff_increment (i : σ) (k : ℕ) (p : MvPolynomial σ R) :
    (increment i p).coeff k = hasse i k p := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq => simp [hp, hq]
  | monomial d a =>
    rw [hasse_monomial]
    have hdec : d = d.erase i + Finsupp.single i (d i) := by
      ext j
      by_cases hj : j = i
      · subst j; simp
      · simp [hj]
    have hsub : d - Finsupp.single i k =
        d.erase i + Finsupp.single i (d i - k) := by
      ext j
      by_cases hj : j = i
      · subst j; simp
      · simp [hj]
    have hm : MvPolynomial.monomial d a =
        MvPolynomial.monomial (d.erase i) a * MvPolynomial.X i ^ (d i) := by
      rw [← MvPolynomial.monomial_add_single, ← hdec]
    rw [hm, map_mul, map_pow,
      increment_monomial_no_var i (d.erase i) a (by simp)]
    have hX : increment i (MvPolynomial.X i : MvPolynomial σ R) =
        Polynomial.C (MvPolynomial.X i) + Polynomial.X := by
      simp [increment]
    rw [hX, Polynomial.coeff_C_mul]
    have ht : (Polynomial.C (MvPolynomial.X i) + Polynomial.X) ^ (d i) =
        Polynomial.taylor (MvPolynomial.X i)
          ((Polynomial.X : Polynomial (MvPolynomial σ R)) ^ (d i)) := by
      simp [add_comm]
    rw [ht, Polynomial.taylor_coeff]
    have hx : (Polynomial.X : Polynomial (MvPolynomial σ R)) ^ (d i) =
        Polynomial.monomial (d i) 1 := (Polynomial.monomial_one_right_eq_X_pow _).symm
    rw [hx, Polynomial.hasseDeriv_monomial, Polynomial.eval_monomial,
      hsub, MvPolynomial.monomial_add_single]
    have hc : (↑((d i).choose k) : MvPolynomial σ R) =
        MvPolynomial.C (↑((d i).choose k) : R) := by simp
    have he : MvPolynomial.C (↑((d i).choose k) : R) *
        MvPolynomial.monomial (d.erase i) a =
        MvPolynomial.monomial (d.erase i) (a * ↑((d i).choose k)) := by
      rw [MvPolynomial.C_mul_monomial, mul_comm]
    rw [hc, ← he]
    ac_rfl

end Langlands.JointHasse
