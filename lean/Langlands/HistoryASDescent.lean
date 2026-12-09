import Langlands.AdditiveSupport
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Data.ZMod.Basic

open Polynomial

namespace Langlands.History

variable {K L : Type*} [Field K] [Field L] [Algebra K L]

/-- Every element of an algebraic simple extension has a representative of
strictly smaller degree than the minimal polynomial. -/
theorem exists_reduced_polynomial_of_mem_adjoin (x y : L) (hx : IsIntegral K x)
    (hy : y ∈ IntermediateField.adjoin K {x}) :
    ∃ g : K[X], Polynomial.aeval x g = y ∧ g.natDegree < (minpoly K x).natDegree := by
  have hy' : y ∈ Algebra.adjoin K {x} := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hx.isAlgebraic]
    exact hy
  obtain ⟨p, hp⟩ := Algebra.adjoin_mem_exists_aeval K x hy'
  refine ⟨p %ₘ minpoly K x, ?_, ?_⟩
  · rw [minpoly.aeval_modByMonic_minpoly]
    exact hp
  · exact Polynomial.natDegree_modByMonic_lt p (minpoly.monic hx) (minpoly.ne_one K x)

/-- Descent of a non-base Artin--Schreier root from a simple extension with
an additive minimal polynomial and prime-field-valued Hasse derivatives. -/
theorem as_descent_of_prime_hasse_coefficients [CharP K 2] [Algebra (ZMod 2) K]
    (x y : L) (a b : K) (d : ℕ) (hd : 0 < d)
    (hmin : minpoly K x = X ^ (2 ^ d) + X + C a)
    (g : K[X]) (hg : Polynomial.aeval x g = y)
    (hgdeg : g.natDegree < 2 ^ d)
    (hy : y ^ 2 + y = algebraMap K L b)
    (hhasse : ∀ k : ℕ, 0 < k → ∃ c : ZMod 2,
      hasseDeriv k g = C (algebraMap (ZMod 2) K c))
    (hnot : y ∉ Set.range (algebraMap K L)) :
    ∃ w : K, w ^ 2 + w = a + b := by
  have hq : 1 < 2 ^ d := by
    have h := Nat.pow_le_pow_right (by decide : 0 < 2) hd
    omega
  have hgpos : 0 < g.natDegree := by
    by_contra hn
    have hz : g.natDegree = 0 := by omega
    have hh := hg
    rw [Polynomial.eq_C_of_natDegree_eq_zero hz, Polynomial.aeval_C] at hh
    exact hnot ⟨g.coeff 0, hh⟩
  have hg0 : g ≠ 0 := by
    intro h
    simp [h] at hgpos
  have hgmonic : g.Monic := by
    obtain ⟨c, hc⟩ := hhasse g.natDegree hgpos
    rw [Polynomial.hasseDeriv_natDegree_eq_C] at hc
    have hc' : g.leadingCoeff = algebraMap (ZMod 2) K c := Polynomial.C_injective hc
    have hlc : g.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hg0
    have hc0 : c ≠ 0 := by
      intro hc0
      rw [hc0, map_zero] at hc'
      exact hlc hc'
    have hc1 : c = 1 := by
      fin_cases c
      · exact (hc0 rfl).elim
      · rfl
    rw [hc1, map_one] at hc'
    exact hc'
  have hhasse' : ∀ k : ℕ, 0 < k → ∃ c : K, hasseDeriv k g = C c := by
    intro k hk
    obtain ⟨c, hc⟩ := hhasse k hk
    exact ⟨algebraMap (ZMod 2) K c, hc⟩
  obtain ⟨i, hi⟩ := Langlands.AdditiveSupport.natDegree_eq_two_pow_of_hasseDeriv_eq_C
    g hhasse' hgpos
  have hid : i < d := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp (by simpa [hi] using hgdeg)
  have hdouble : 2 * g.natDegree ≤ 2 ^ d := by
    rw [hi, ← pow_succ']
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hpowdeg : (g ^ 2).natDegree = 2 * g.natDegree := by
    simp [hgmonic.natDegree_pow]
  have hlt : g.natDegree < (g ^ 2).natDegree := by omega
  have hsumdeg : (g ^ 2 + g).natDegree = 2 * g.natDegree := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hlt, hpowdeg]
  have hC : (C b : K[X]).natDegree < (g ^ 2 + g).natDegree := by
    simp only [Polynomial.natDegree_C, hsumdeg]
    omega
  have hrmonic : (g ^ 2 + g + C b).Monic :=
    ((hgmonic.pow 2).add_of_left (Polynomial.degree_lt_degree hlt)).add_of_left
      (Polynomial.degree_lt_degree hC)
  have hrdeg : (g ^ 2 + g + C b).natDegree ≤ 2 ^ d := by
    rw [Polynomial.natDegree_add_eq_left_of_natDegree_lt hC, hsumdeg]
    exact hdouble
  have hminmonic : (minpoly K x).Monic := by
    rw [hmin, add_assoc]
    apply Polynomial.monic_X_pow_add
    have hlt' : (X + C a : K[X]).degree < (X ^ (2 ^ d) : K[X]).degree := by
      apply Polynomial.degree_lt_degree
      simpa using hq
    simpa using hlt'
  have hmindeg : (minpoly K x).natDegree = 2 ^ d := by
    rw [hmin, add_assoc, Polynomial.natDegree_add_eq_left_of_natDegree_lt]
    · simp
    · simpa using hq
  have hroot : Polynomial.aeval x (g ^ 2 + g + C b) = 0 := by
    let : CharP L 2 := charP_of_injective_ringHom (algebraMap K L).injective 2
    simp only [map_add, map_pow, Polynomial.aeval_C, hg, hy]
    exact CharTwo.add_self_eq_zero _
  have hpoly : g ^ 2 + g + C b = minpoly K x := by
    apply Polynomial.eq_of_monic_of_dvd_of_natDegree_le hminmonic hrmonic
      (minpoly.dvd K x hroot)
    simpa only [hmindeg] using hrdeg
  rw [hmin] at hpoly
  have hconst := congrArg (Polynomial.constantCoeff : K[X] →+* K) hpoly
  simp only [map_add, map_pow] at hconst
  change g.coeff 0 ^ 2 + g.coeff 0 + (C b).coeff 0 =
    (X : K[X]).coeff 0 ^ (2 ^ d) + (X : K[X]).coeff 0 + (C a).coeff 0 at hconst
  simp at hconst
  refine ⟨g.coeff 0, ?_⟩
  have hb2 : b + b = 0 := CharTwo.add_self_eq_zero _
  calc
    g.coeff 0 ^ 2 + g.coeff 0 = (g.coeff 0 ^ 2 + g.coeff 0 + b) + b := by rw [add_assoc, hb2, add_zero]
    _ = a + b := by rw [hconst]

end Langlands.History
