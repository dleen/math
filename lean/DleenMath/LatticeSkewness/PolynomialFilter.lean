import DleenMath.LatticeSkewness.FourClassFilter

/-!
# The integer filter polynomial with the required degree and constant term
-/

namespace DleenMath.LatticeSkewness

open scoped BigOperators

noncomputable section

theorem polynomial_of_cyclic_coefficients {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    (a : ZMod n → ℤ) (ha₀ : a 0 = 1) (halast : a (-1) = 0) :
    ∃ F : Polynomial ℤ, F.coeff 0 = 1 ∧ F.natDegree ≤ n - 2 ∧
      ∀ i : Fin n, F.coeff i.val = a (i.val : ZMod n) := by
  classical
  let F : Polynomial ℤ := ∑ i : Fin n, Polynomial.monomial i.val (a (i.val : ZMod n))
  have hcoeff (i : Fin n) : F.coeff i.val = a (i.val : ZMod n) := by
    dsimp only [F]
    rw [Polynomial.finsetSum_coeff]
    simp only [Polynomial.coeff_monomial_apply, ← Fin.ext_iff]
    simp
  refine ⟨F, ?_, ?_, hcoeff⟩
  · have h := hcoeff ⟨0, by omega⟩
    simpa only [Nat.cast_zero, ha₀] using h
  · have hneg : ((n - 1 : ℕ) : ZMod n) = -1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ n), ZMod.natCast_self, Nat.cast_one, zero_sub]
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro i _
    by_cases hi : i.val = n - 1
    · have hc : a (i.val : ZMod n) = 0 := by rw [hi, hneg, halast]
      simp [hc]
    · exact (Polynomial.natDegree_monomial_le _).trans (by omega)

theorem finEquiv_natCast (n : ℕ) [NeZero n] (i : Fin n) :
    (ZMod.finEquiv n) i = (i.val : ZMod n) := by
  cases n with
  | zero => exact Fin.elim0 i
  | succ n =>
    apply Fin.ext
    change i.val = i.val % (n + 1)
    exact (Nat.mod_eq_of_lt i.isLt).symm

/-- The Section 4 filter polynomial, including its constant coefficient,
degree bound, and constant residue on every shift. -/
theorem exists_fourClass_polynomial_filter {m : ℕ} [NeZero m]
    (hm : 1 < m) (hodd : Odd m) (hsq : Squarefree m) :
    ∃ F : Polynomial ℤ, F.coeff 0 = 1 ∧ F.natDegree ≤ 4 * m - 2 ∧
      ∃ c : ZMod (cyclotomicModulus m), ∀ u : ZMod (4 * m),
        ∑ i : Fin (4 * m), (F.coeff i.val : ZMod (cyclotomicModulus m)) *
          (fourClassReference hsq hodd ((m + 1) / 2) (u + i.val) : ZMod (cyclotomicModulus m)) = c := by
  obtain ⟨a, ha₀, halast, c, hc⟩ := exists_fourClass_integer_filter hm hodd hsq
  obtain ⟨F, hF₀, hdeg, hcoeff⟩ := polynomial_of_cyclic_coefficients (by omega : 2 ≤ 4 * m) a ha₀ halast
  refine ⟨F, hF₀, hdeg, c, fun u => ?_⟩
  simp_rw [hcoeff]
  have hsum :
      (∑ i : Fin (4 * m), (a (i.val : ZMod (4 * m)) : ZMod (cyclotomicModulus m)) *
        (fourClassReference hsq hodd ((m + 1) / 2) (u + i.val) : ZMod (cyclotomicModulus m))) =
      ∑ j : ZMod (4 * m), (a j : ZMod (cyclotomicModulus m)) *
        (fourClassReference hsq hodd ((m + 1) / 2) (u + j) : ZMod (cyclotomicModulus m)) := by
    apply Fintype.sum_equiv (ZMod.finEquiv (4 * m)).toEquiv
    intro i
    simp only [RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv]
    rw [finEquiv_natCast]
  exact hsum.trans (hc u)

end

end DleenMath.LatticeSkewness
