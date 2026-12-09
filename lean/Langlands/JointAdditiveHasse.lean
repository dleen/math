import Langlands.JointAdditiveSupport
import Langlands.JointHasse
import Mathlib.Algebra.MvPolynomial.Degrees

/-! Adapters from the concrete partial Hasse operators to joint additive support. -/

namespace Langlands.JointAdditiveSupport

open MvPolynomial

variable {σ R : Type*} [Field R]

/-- Constant positive partial Hasse derivatives supply the coefficient interface. -/
theorem constantHasseCoefficients_of_hasse_eq_C (P : MvPolynomial σ R)
    (h : ∀ (i : σ) (r : ℕ), 0 < r →
      ∃ c : R, JointHasse.hasse i r P = C c) :
    ConstantHasseCoefficients P := by
  intro i r hr d hd
  obtain ⟨c, hc⟩ := h i r hr
  have he := congrArg (fun Q : MvPolynomial σ R => Q.coeff d) hc
  rw [JointHasse.coeff_hasse, coeff_C_of_ne_zero hd] at he
  exact he

/-- The constant coefficient of a pure Hasse derivative is its source coefficient.
Thus prime-field derivative constants retain their prime-field provenance. -/
theorem primeHasseCoefficients_of_hasse_eq_C [Algebra (ZMod 2) R]
    (P : MvPolynomial σ R)
    (h : ∀ (i : σ) (r : ℕ), 0 < r →
      ∃ c : ZMod 2, JointHasse.hasse i r P = C (algebraMap (ZMod 2) R c)) :
    PrimeHasseCoefficients P := by
  intro i r hr
  obtain ⟨c, hc⟩ := h i r hr
  refine ⟨c, ?_⟩
  have he := congrArg (fun Q : MvPolynomial σ R => Q.coeff 0) hc
  simpa only [JointHasse.coeff_hasse, zero_add, Finsupp.zero_apply,
    Nat.choose_self, Nat.cast_one, mul_one, coeff_zero_C] using he

variable [CharP R 2]

/-- Concrete partial Hasse constancy excludes all mixed and non-Frobenius terms. -/
theorem supported_eq_single_two_pow_of_hasse_eq_C (P : MvPolynomial σ R)
    (h : ∀ (i : σ) (r : ℕ), 0 < r →
      ∃ c : R, JointHasse.hasse i r P = C c)
    (e : σ →₀ ℕ) (he : e ≠ 0) (hc : P.coeff e ≠ 0) :
    ∃ (i : σ) (j : ℕ), e = Finsupp.single i (2 ^ j) :=
  supported_eq_single_two_pow P (constantHasseCoefficients_of_hasse_eq_C P h) e he hc

/-- The exact bounded decomposition, with prime-field coefficients, from the
concrete derivative hypothesis produced by a minimal-relation argument. -/
theorem exists_prime_frobenius_sums_of_hasse_eq_C [Fintype σ] [Algebra (ZMod 2) R]
    (P : MvPolynomial σ R)
    (h : ∀ (i : σ) (r : ℕ), 0 < r →
      ∃ c : ZMod 2, JointHasse.hasse i r P = C (algebraMap (ZMod 2) R c))
    (D : σ → ℕ) (hdeg : ∀ e ∈ P.support, ∀ i, e i < 2 ^ D i) :
    ∃ c : σ → ℕ → ZMod 2,
      (∀ i j, P.coeff (Finsupp.single i (2 ^ j)) = algebraMap (ZMod 2) R (c i j)) ∧
      P = C (P.coeff 0) + ∑ i, ∑ j ∈ Finset.range (D i),
        C (algebraMap (ZMod 2) R (c i j)) * X i ^ (2 ^ j) := by
  have hc : ConstantHasseCoefficients P :=
    constantHasseCoefficients_of_hasse_eq_C P (fun i r hr => by
      obtain ⟨c, hh⟩ := h i r hr
      exact ⟨algebraMap (ZMod 2) R c, hh⟩)
  exact exists_prime_frobenius_sums P hc
    (primeHasseCoefficients_of_hasse_eq_C P h) D hdeg

/-- The concrete derivative hypothesis exposes exactly the two finite chains
needed by the joint-history Frobenius-relation obstruction. -/
theorem aeval_eq_constant_add_two_frobenius_sums_of_hasse_eq_C
    {L : Type*} [CommRing L] [Algebra R L]
    (P : MvPolynomial (Fin 2) R)
    (h : ∀ (i : Fin 2) (r : ℕ), 0 < r →
      ∃ c : R, JointHasse.hasse i r P = C c)
    (D : Fin 2 → ℕ) (hdeg : ∀ e ∈ P.support, ∀ i, e i < 2 ^ D i)
    (x : Fin 2 → L) :
    aeval x P = algebraMap R L (P.coeff 0) +
      (∑ j ∈ Finset.range (D 0),
        algebraMap R L (P.coeff (Finsupp.single 0 (2 ^ j))) * x 0 ^ (2 ^ j)) +
      ∑ j ∈ Finset.range (D 1),
        algebraMap R L (P.coeff (Finsupp.single 1 (2 ^ j))) * x 1 ^ (2 ^ j) :=
  aeval_eq_constant_add_two_frobenius_sums P
    (constantHasseCoefficients_of_hasse_eq_C P h) D hdeg x

/-- No degree hypothesis is needed for existence of a finite decomposition:
each variable's ordinary degree is already a sufficient Frobenius index bound. -/
theorem exists_prime_frobenius_sums_unbounded [Fintype σ] [Algebra (ZMod 2) R]
    (P : MvPolynomial σ R)
    (h : ∀ (i : σ) (r : ℕ), 0 < r →
      ∃ c : ZMod 2, JointHasse.hasse i r P = C (algebraMap (ZMod 2) R c)) :
    ∃ c : σ → ℕ → ZMod 2,
      (∀ i j, P.coeff (Finsupp.single i (2 ^ j)) = algebraMap (ZMod 2) R (c i j)) ∧
      P = C (P.coeff 0) + ∑ i, ∑ j ∈ Finset.range (P.degreeOf i),
        C (algebraMap (ZMod 2) R (c i j)) * X i ^ (2 ^ j) := by
  apply exists_prime_frobenius_sums_of_hasse_eq_C P h (fun i => P.degreeOf i)
  intro e he i
  exact (le_degreeOf_of_mem_support i he).trans_lt
    (Nat.lt_pow_self (by decide : 1 < 2))

end Langlands.JointAdditiveSupport
