import Langlands.AdditiveSupport
import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# Joint additive support from constant partial Hasse derivatives

The coefficient interface is the coefficient formula for a partial Hasse
derivative, away from its constant coefficient. Differentiating through an
entire positive coordinate first excludes mixed monomials. Lucas's theorem
then says that the remaining pure degree is a power of two.
-/

namespace Langlands.JointAdditiveSupport

open MvPolynomial

variable {σ R : Type*} [Field R] [CharP R 2]

/-- Every positive partial Hasse derivative has no nonconstant coefficient.
This interface is independent of the implementation of Hasse differentiation. -/
def ConstantHasseCoefficients (P : MvPolynomial σ R) : Prop :=
  ∀ (i : σ) (r : ℕ), 0 < r → ∀ d : σ →₀ ℕ, d ≠ 0 →
    P.coeff (d + Finsupp.single i r) * (Nat.choose (d i + r) r : R) = 0

omit [CharP R 2] in
/-- A supported nonconstant exponent has only one nonzero coordinate. -/
theorem supported_eq_single (P : MvPolynomial σ R)
    (h : ConstantHasseCoefficients P) (e : σ →₀ ℕ)
    (he : e ≠ 0) (hc : P.coeff e ≠ 0) :
    ∃ i : σ, 0 < e i ∧ e = Finsupp.single i (e i) := by
  classical
  have hex : ∃ i, e i ≠ 0 := by
    by_contra! hh
    exact he (Finsupp.ext hh)
  obtain ⟨i, hi⟩ := hex
  have herase : e.erase i = 0 := by
    by_contra hh
    have hz := h i (e i) (Nat.pos_of_ne_zero hi) (e.erase i) hh
    apply hc
    simpa only [Finsupp.erase_add_single, Finsupp.erase_same, zero_add,
      Nat.choose_self, Nat.cast_one, mul_one] using hz
  refine ⟨i, Nat.pos_of_ne_zero hi, ?_⟩
  have hh := Finsupp.erase_add_single i e
  rw [herase, zero_add] at hh
  exact hh.symm

/-- The positive degree of a supported pure monomial is a power of two. -/
theorem single_degree_eq_two_pow (P : MvPolynomial σ R)
    (h : ConstantHasseCoefficients P) (i : σ) (k : ℕ)
    (hk : 0 < k) (hc : P.coeff (Finsupp.single i k) ≠ 0) :
    ∃ j : ℕ, k = 2 ^ j := by
  classical
  refine ⟨multiplicity 2 k, ?_⟩
  apply Choose.eq_pow_multiplicity_of_choose_modEq_zero_nat hk
  intro r hr
  have hrpos : 0 < r := (Finset.mem_Icc.mp hr).1
  have hrk : r < k := by
    have := (Finset.mem_Icc.mp hr).2
    omega
  have hd : (Finsupp.single i (k - r) : σ →₀ ℕ) ≠ 0 := by
    exact Finsupp.single_ne_zero.mpr (Nat.sub_ne_zero_of_lt hrk)
  have hz := h i r hrpos (Finsupp.single i (k - r)) hd
  rw [← Finsupp.single_add, Finsupp.single_eq_same, Nat.sub_add_cancel hrk.le] at hz
  have hchoose : (k.choose r : R) = 0 := (mul_eq_zero.mp hz).resolve_left hc
  exact Nat.modEq_zero_iff_dvd.mpr ((CharP.cast_eq_zero_iff R 2 _).mp hchoose)

/-- The support consists only of the scalar term and pure Frobenius monomials. -/
theorem supported_eq_single_two_pow (P : MvPolynomial σ R)
    (h : ConstantHasseCoefficients P) (e : σ →₀ ℕ)
    (he : e ≠ 0) (hc : P.coeff e ≠ 0) :
    ∃ (i : σ) (j : ℕ), e = Finsupp.single i (2 ^ j) := by
  obtain ⟨i, hi, heq⟩ := supported_eq_single P h e he hc
  obtain ⟨j, hj⟩ := single_degree_eq_two_pow P h i (e i) hi (heq ▸ hc)
  exact ⟨i, j, heq.trans (congrArg (Finsupp.single i) hj)⟩

/-- A rectangular degree bound bounds the index of each surviving Frobenius
power, without introducing any coefficient outside the original support. -/
theorem bounded_support (P : MvPolynomial σ R)
    (h : ConstantHasseCoefficients P) (D : σ → ℕ)
    (hdeg : ∀ e ∈ P.support, ∀ i, e i < 2 ^ D i)
    (e : σ →₀ ℕ) (he : e ≠ 0) (hc : P.coeff e ≠ 0) :
    ∃ (i : σ) (j : ℕ), j < D i ∧ e = Finsupp.single i (2 ^ j) := by
  classical
  obtain ⟨i, j, hj⟩ := supported_eq_single_two_pow P h e he hc
  refine ⟨i, j, ?_, hj⟩
  apply (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp
  have hb := hdeg e (MvPolynomial.mem_support_iff.mpr hc) i
  simpa only [hj, Finsupp.single_eq_same] using hb

private theorem single_two_pow_injective :
    Function.Injective (fun ij : Σ _ : σ, ℕ => Finsupp.single ij.1 (2 ^ ij.2)) := by
  intro a b hab
  rcases (Finsupp.single_eq_single_iff _ _ _ _).mp hab with h | h
  · obtain ⟨i, j⟩ := a
    obtain ⟨i', j'⟩ := b
    dsimp only at h
    obtain ⟨rfl, hh⟩ := h
    have hj : j = j' := Nat.pow_right_injective (by decide : 2 ≤ 2) hh
    subst j'
    rfl
  · exact (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0) h.1).elim

/-- Exact reconstruction as scalar plus the bounded pure Frobenius chains.
Every displayed coefficient is the coefficient of that same monomial in P. -/
theorem eq_constant_add_frobenius_sums [Fintype σ]
    (P : MvPolynomial σ R) (h : ConstantHasseCoefficients P) (D : σ → ℕ)
    (hdeg : ∀ e ∈ P.support, ∀ i, e i < 2 ^ D i) :
    P = C (P.coeff 0) + ∑ i, ∑ j ∈ Finset.range (D i),
      C (P.coeff (Finsupp.single i (2 ^ j))) * X i ^ (2 ^ j) := by
  classical
  let t : Finset (Σ _ : σ, ℕ) := Finset.univ.sigma (fun i => Finset.range (D i))
  let u : Finset (σ →₀ ℕ) := t.image (fun ij => Finsupp.single ij.1 (2 ^ ij.2))
  have h0 : 0 ∉ u := by
    simp only [u, Finset.mem_image, not_exists]
    intro ij ⟨_, hij⟩
    exact (pow_ne_zero _ (by decide : (2 : ℕ) ≠ 0))
      (Finsupp.single_eq_zero.mp hij)
  have hsub : P.support ⊆ insert 0 u := by
    intro e he
    by_cases he0 : e = 0
    · simp [he0]
    obtain ⟨i, j, hj, rfl⟩ := bounded_support P h D hdeg e he0
      (MvPolynomial.mem_support_iff.mp he)
    apply Finset.mem_insert_of_mem
    apply Finset.mem_image.mpr
    exact ⟨⟨i, j⟩, by simp [t, hj], rfl⟩
  calc
    P = ∑ e ∈ P.support, monomial e (P.coeff e) := P.as_sum
    _ = ∑ e ∈ insert 0 u, monomial e (P.coeff e) := by
      apply Finset.sum_subset hsub
      intro e _ he
      simp [MvPolynomial.notMem_support_iff.mp he]
    _ = C (P.coeff 0) + ∑ i, ∑ j ∈ Finset.range (D i),
        C (P.coeff (Finsupp.single i (2 ^ j))) * X i ^ (2 ^ j) := by
      rw [Finset.sum_insert h0, ← C_apply]
      congr 1
      dsimp only [u]
      rw [Finset.sum_image (fun a _ b _ hab => single_two_pow_injective hab)]
      dsimp only [t]
      rw [Finset.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      apply Finset.sum_congr rfl
      intro j _
      exact C_mul_X_pow_eq_monomial.symm

/-- Evaluation preserves the exact two Frobenius chains and the scalar term.
The bounds `D 0` and `D 1` can be different, as needed for mixed histories. -/
theorem aeval_eq_constant_add_two_frobenius_sums
    {L : Type*} [CommRing L] [Algebra R L]
    (P : MvPolynomial (Fin 2) R) (h : ConstantHasseCoefficients P)
    (D : Fin 2 → ℕ) (hdeg : ∀ e ∈ P.support, ∀ i, e i < 2 ^ D i)
    (x : Fin 2 → L) :
    aeval x P = algebraMap R L (P.coeff 0) +
      (∑ j ∈ Finset.range (D 0),
        algebraMap R L (P.coeff (Finsupp.single 0 (2 ^ j))) * x 0 ^ (2 ^ j)) +
      ∑ j ∈ Finset.range (D 1),
        algebraMap R L (P.coeff (Finsupp.single 1 (2 ^ j))) * x 1 ^ (2 ^ j) := by
  have hh := congrArg (aeval x) (eq_constant_add_frobenius_sums P h D hdeg)
  simpa only [map_add, map_sum, map_mul, map_pow, aeval_C, aeval_X,
    Fin.sum_univ_two, add_assoc] using hh

/-- The constant coefficients of the pure positive Hasse derivatives lie in
the prime field. The scalar coefficient of P itself is deliberately unrestricted. -/
def PrimeHasseCoefficients [Algebra (ZMod 2) R] (P : MvPolynomial σ R) : Prop :=
  ∀ (i : σ) (r : ℕ), 0 < r →
    ∃ c : ZMod 2, P.coeff (Finsupp.single i r) = algebraMap (ZMod 2) R c

/-- Prime-field derivative constants give actual prime-field coefficients in
the Frobenius-chain expression, not just coefficients in the larger field. -/
theorem exists_prime_frobenius_sums [Fintype σ] [Algebra (ZMod 2) R]
    (P : MvPolynomial σ R) (h : ConstantHasseCoefficients P)
    (hp : PrimeHasseCoefficients P) (D : σ → ℕ)
    (hdeg : ∀ e ∈ P.support, ∀ i, e i < 2 ^ D i) :
    ∃ c : σ → ℕ → ZMod 2,
      (∀ i j, P.coeff (Finsupp.single i (2 ^ j)) = algebraMap (ZMod 2) R (c i j)) ∧
      P = C (P.coeff 0) + ∑ i, ∑ j ∈ Finset.range (D i),
        C (algebraMap (ZMod 2) R (c i j)) * X i ^ (2 ^ j) := by
  classical
  have hh : ∀ (i : σ) (j : ℕ), ∃ c : ZMod 2,
      P.coeff (Finsupp.single i (2 ^ j)) = algebraMap (ZMod 2) R c := by
    intro i j
    exact hp i (2 ^ j) (pow_pos (by decide : 0 < (2 : ℕ)) j)
  choose c hc using hh
  refine ⟨c, hc, ?_⟩
  simpa only [hc] using eq_constant_add_frobenius_sums P h D hdeg

end Langlands.JointAdditiveSupport
