import Langlands.FrobeniusSlice

/-!
# Finite Frobenius decompositions in the rational base

The monomials `1, z, ..., z^(2^s-1)` span the rational function field over its
`2^s`-power subfield. Clearing one denominator makes this a finite polynomial
calculation.
-/

open scoped Polynomial RatFunc

namespace Langlands.History

/-- Polynomial coefficients split into their finitely many Frobenius residues. -/
theorem polynomial_frobenius_decomposition (s : ℕ) (P : F₂[X]) :
    ∃ c : Fin (2 ^ s) → Base,
      (P : Base) = ∑ i, RatFunc.X ^ i.val * c i ^ (2 ^ s) := by
  classical
  have hM : 0 < 2 ^ s := by positivity
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
      obtain ⟨c, hc⟩ := hP
      obtain ⟨d, hd⟩ := hQ
      refine ⟨fun i => c i + d i, ?_⟩
      simp only [RatFunc.coePolynomial_eq_algebraMap, map_add] at hc hd ⊢
      rw [hc, hd, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [add_pow_char_pow, mul_add]
  | monomial n r =>
      let i : Fin (2 ^ s) := ⟨n % (2 ^ s), Nat.mod_lt n hM⟩
      refine ⟨fun j => if j = i then RatFunc.C r * RatFunc.X ^ (n / (2 ^ s)) else 0, ?_⟩
      rw [Finset.sum_eq_single i]
      · simp only [ite_true, RatFunc.coePolynomial_eq_algebraMap,
          RatFunc.algebraMap_monomial, mul_pow, ← map_pow, ZMod.pow_card_pow]
        rw [← pow_mul]
        have hn : i.val + n / (2 ^ s) * (2 ^ s) = n := by
          simpa only [i, Nat.mul_comm] using Nat.mod_add_div n (2 ^ s)
        calc
          RatFunc.C r * RatFunc.X ^ n = RatFunc.C r * RatFunc.X ^
              (i.val + n / (2 ^ s) * (2 ^ s)) := by rw [hn]
          _ = RatFunc.X ^ i.val *
              (RatFunc.C r * RatFunc.X ^ (n / (2 ^ s) * (2 ^ s))) := by
                rw [pow_add]
                ring
      · intro j _ hji
        simp [hji]
      · simp

/-- Clearing the denominator to its Frobenius power extends the finite
decomposition from polynomials to every rational function. -/
theorem rational_frobenius_decomposition (s : ℕ) (a : Base) :
    ∃ c : Fin (2 ^ s) → Base,
      a = ∑ i, RatFunc.X ^ i.val * c i ^ (2 ^ s) := by
  classical
  let M := 2 ^ s
  have hM : 0 < M := by dsimp [M]; positivity
  let D : Base := algebraMap F₂[X] Base a.denom
  have hD : D ≠ 0 := RatFunc.algebraMap_ne_zero a.denom_ne_zero
  obtain ⟨c, hc⟩ := polynomial_frobenius_decomposition s (a.num * a.denom ^ (M - 1))
  refine ⟨fun i => c i / D, ?_⟩
  have hnum : (algebraMap F₂[X] Base a.num) / D = a := RatFunc.num_div_denom a
  have hpow : D ^ (M - 1) * D = D ^ M := by
    rw [← pow_succ, Nat.sub_add_cancel hM]
  have ha : a * D ^ M = (a.num * a.denom ^ (M - 1) : F₂[X]) := by
    calc
      a * D ^ M = (algebraMap F₂[X] Base a.num) / D * D ^ M := by rw [hnum]
      _ = algebraMap F₂[X] Base (a.num * a.denom ^ (M - 1)) := by
        rw [map_mul, map_pow, ← hpow]
        field_simp [D]
        rfl
  apply (mul_left_inj' (pow_ne_zero M hD)).mp
  calc
    a * D ^ M = ∑ i, RatFunc.X ^ i.val * c i ^ M := ha.trans hc
    _ = (∑ i, RatFunc.X ^ i.val * (c i / D) ^ M) * D ^ M := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      rw [div_pow, mul_assoc, div_mul_cancel₀ _ (pow_ne_zero M hD)]

end Langlands.History
