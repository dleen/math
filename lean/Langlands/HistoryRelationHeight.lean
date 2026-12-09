import Mathlib.Algebra.Polynomial.Bivariate
import Mathlib.Algebra.Polynomial.Div
import Mathlib.FieldTheory.RatFunc.Basic
import Mathlib.Tactic

open Polynomial
open scoped Polynomial RatFunc

namespace Langlands.History

variable {F : Type*} [Field F]

private theorem swap_coeff_coeff (P : Polynomial (Polynomial F)) (i j : ℕ) :
    ((Polynomial.Bivariate.swap P).coeff i).coeff j = (P.coeff j).coeff i := by
  induction P using Polynomial.induction_on' with
  | add P Q hP hQ =>
    simp only [map_add, Polynomial.coeff_add, hP, hQ]
  | monomial n f =>
    simp only [Polynomial.Bivariate.swap_monomial, Polynomial.coeff_mul_C,
      Polynomial.coeff_map, Polynomial.coeff_C_mul_X_pow, Polynomial.coeff_monomial]
    split_ifs <;> simp_all

/-- A bivariate polynomial whose coefficient polynomials have degree at most
`h` has degree at most `h` after interchanging the two variables. -/
private theorem swap_natDegree_le_of_coeff_height (P : Polynomial (Polynomial F)) (h : ℕ)
    (hh : ∀ i, (P.coeff i).natDegree ≤ h) :
    (Polynomial.Bivariate.swap P).natDegree ≤ h := by
  apply Polynomial.natDegree_le_iff_coeff_eq_zero.mpr
  intro i hi
  ext j
  rw [swap_coeff_coeff]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hh j) hi)

/-- If a nonzero bivariate polynomial is divisible over the rational function
field by `Y^q + Y + B`, then its maximum coefficient degree in the first
variable is at least `natDegree B`, independently of its degree in `Y`. -/
theorem relation_coefficient_height_bound (P : Polynomial (Polynomial F))
    (B : Polynomial F) (q h : ℕ) (hq : 1 < q) (hP : P ≠ 0)
    (hh : ∀ i, (P.coeff i).natDegree ≤ h)
    (hdiv : (Polynomial.X ^ q + Polynomial.X + Polynomial.C
      (algebraMap (Polynomial F) (RatFunc F) B) : Polynomial (RatFunc F)) ∣
        P.map (algebraMap (Polynomial F) (RatFunc F))) :
    B.natDegree ≤ h := by
  let M : Polynomial (Polynomial F) := Polynomial.X ^ q + Polynomial.X + Polynomial.C B
  have hMmonic : M.Monic := by
    dsimp only [M]
    rw [add_assoc]
    apply Polynomial.monic_X_pow_add
    have hlt : (Polynomial.X + Polynomial.C B : Polynomial (Polynomial F)).degree <
        (Polynomial.X ^ q : Polynomial (Polynomial F)).degree := by
      apply Polynomial.degree_lt_degree
      simpa using hq
    simpa using hlt
  have hMmap : M.map (algebraMap (Polynomial F) (RatFunc F)) =
      (Polynomial.X ^ q + Polynomial.X + Polynomial.C
        (algebraMap (Polynomial F) (RatFunc F) B) : Polynomial (RatFunc F)) := by
    simp [M]
  have hdiv' : M ∣ P := by
    apply (Polynomial.map_dvd_map (algebraMap (Polynomial F) (RatFunc F))
      (RatFunc.algebraMap_injective F) hMmonic).mp
    rw [hMmap]
    exact hdiv
  have hswdiv : Polynomial.Bivariate.swap M ∣ Polynomial.Bivariate.swap P :=
    map_dvd Polynomial.Bivariate.swap.toRingHom hdiv'
  have hswP : Polynomial.Bivariate.swap P ≠ 0 := by
    intro hz
    apply hP
    apply Polynomial.Bivariate.swap.injective
    simpa using hz
  have hle : (Polynomial.Bivariate.swap M).natDegree ≤
      (Polynomial.Bivariate.swap P).natDegree := Polynomial.natDegree_le_of_dvd hswdiv hswP
  have hheight := swap_natDegree_le_of_coeff_height P h hh
  by_cases hB : B.natDegree = 0
  · omega
  · have hBpos : 0 < B.natDegree := Nat.pos_of_ne_zero hB
    have hswapM : Polynomial.Bivariate.swap M =
        B.map Polynomial.C + Polynomial.C (Polynomial.X ^ q + Polynomial.X) := by
      simp only [M, map_add, map_pow, Polynomial.Bivariate.swap_Y,
        Polynomial.Bivariate.swap_C]
      rw [← Polynomial.C_pow, ← Polynomial.C_add]
      ac_rfl
    have hMapDeg : (B.map Polynomial.C).natDegree = B.natDegree :=
      Polynomial.natDegree_map_eq_of_injective Polynomial.C_injective B
    have hconst : (Polynomial.C (Polynomial.X ^ q + Polynomial.X) :
        Polynomial (Polynomial F)).natDegree < (B.map Polynomial.C).natDegree := by
      rw [Polynomial.natDegree_C, hMapDeg]
      exact hBpos
    have hswapdeg : (Polynomial.Bivariate.swap M).natDegree = B.natDegree := by
      rw [hswapM, Polynomial.natDegree_add_eq_left_of_natDegree_lt hconst, hMapDeg]
    omega

end Langlands.History
