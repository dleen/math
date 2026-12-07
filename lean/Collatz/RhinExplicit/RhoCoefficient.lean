/-
The positive-companion definitions and the `X ↦ -X` lemmas below are copied
(with `private` removed, `NPoly` written as `ℕ[X]`, namespace changed) from
`Collatz/PositiveDensityArchive/Erdos1135/NumberTheory/Rhin/LiteralSupport.lean`,
ported from ProofAtlas positive-original snapshot 84c8dc7727b8 (Apache-2.0; see
Collatz/PositiveDensityArchive/LICENSE).  The archive file is not edited.
-/
import Collatz.PositiveDensityArchive.Erdos1135.NumberTheory.Rhin.LargeHeight

/-!
# The `ρ = 14/5` coefficient bound for Rhin's literal square

The port bounds every coefficient of `P_n²` uniformly by evaluating the
positive companion `P⁺` at `1`, which gives growth `24^n` and, with
`lcm(1..N) ≤ 3^N`, row growth `72^(2n)` and the integer exponent `13`.

Here the companion is evaluated at `ρ = 14/5` instead.  For a polynomial with
nonnegative coefficients, `coeff_k(Q) ρ^k ≤ Q(ρ)`, and the row denominators use
only the three central coefficients `k ∈ {2n, 2n+1, 2n+2}`, so

  `|coeff_k(P_n²)| ≤ 12^14 P⁺(ρ)² / ρ^(2n) ≤ 12^14 (9021/500)^(2n)`  for `k ≥ 2n`,

using `P⁺(14/5) ≤ (63147/1250)^n` (thousandth exponent envelopes
`705, 553, 448, 110, 39, 55` and one exact rational certificate).  Hence
`|q_{n,j}| ≤ 1296 (12^7)^2 ((27063/500)^2)^n`, and since
`(27063/500) (717/1000)^12 < 1` the integer exponent drops to `12`.
-/

namespace Collatz
namespace RhinExplicit

open Erdos1135.NumberTheory.Rhin
open Polynomial
open scoped BigOperators

noncomputable section

def positiveRhinFactor : Fin 6 → ℕ[X] :=
  ![X + C 3,
    X + C 2,
    X + C 4,
    C 5 * X + C 12,
    C 17 * X ^ 2 + C 102 * X + C 144,
    C 19 * X ^ 2 + C 108 * X + C 144]

def positiveRhinProduct (n : ℕ) : ℕ[X] :=
  ∏ i : Fin 6, positiveRhinFactor i ^ literalRhinMultiplicity i n

def positiveRhinFactorInt (i : Fin 6) : ℤ[X] :=
  (positiveRhinFactor i).map (Nat.castRingHom ℤ)

def positiveRhinSquareInt (n : ℕ) : ℤ[X] :=
  C ((12 : ℤ) ^ 14) *
    ((positiveRhinProduct n).map (Nat.castRingHom ℤ)) ^ 2

theorem literal_factor_comp_neg_X_sq (i : Fin 6) :
    ((literalRhinFactor i).comp (-X)) ^ 2 =
      (positiveRhinFactorInt i) ^ 2 := by
  fin_cases i <;>
    simp [literalRhinFactor, literalRhinFactor1, literalRhinFactor2,
      literalRhinFactor3, literalRhinFactor4, literalRhinFactor5,
      literalRhinFactor6, positiveRhinFactorInt, positiveRhinFactor,
      Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp,
      Polynomial.pow_comp] <;>
    ring

theorem pow_sq_eq_sq_pow {R : Type*} [CommMonoid R]
    (a : R) (m : ℕ) : (a ^ m) ^ 2 = (a ^ 2) ^ m := by
  calc
    (a ^ m) ^ 2 = a ^ (m * 2) := (pow_mul _ _ _).symm
    _ = a ^ (2 * m) := by rw [Nat.mul_comm]
    _ = (a ^ 2) ^ m := pow_mul _ _ _

theorem literal_product_comp_neg_X_sq (n : ℕ) :
    ((∏ i : Fin 6,
        literalRhinFactor i ^ literalRhinMultiplicity i n).comp (-X)) ^ 2 =
      ((positiveRhinProduct n).map (Nat.castRingHom ℤ)) ^ 2 := by
  rw [Polynomial.prod_comp]
  simp only [Polynomial.pow_comp]
  rw [show (positiveRhinProduct n).map (Nat.castRingHom ℤ) =
      ∏ i : Fin 6,
        positiveRhinFactorInt i ^ literalRhinMultiplicity i n by
    unfold positiveRhinProduct
    rw [Polynomial.map_prod]
    apply Finset.prod_congr rfl
    intro i hi
    simp [positiveRhinFactorInt]]
  rw [← Finset.prod_pow (Finset.univ : Finset (Fin 6)) 2,
    ← Finset.prod_pow (Finset.univ : Finset (Fin 6)) 2]
  apply Finset.prod_congr rfl
  intro i hi
  calc
    (((literalRhinFactor i).comp (-X)) ^ literalRhinMultiplicity i n) ^ 2 =
        (((literalRhinFactor i).comp (-X)) ^ 2) ^
          literalRhinMultiplicity i n := pow_sq_eq_sq_pow _ _
    _ = ((positiveRhinFactorInt i) ^ 2) ^ literalRhinMultiplicity i n := by
      rw [literal_factor_comp_neg_X_sq]
    _ = ((positiveRhinFactorInt i) ^ literalRhinMultiplicity i n) ^ 2 :=
      (pow_sq_eq_sq_pow _ _).symm

theorem literalRhinPolynomial_sq_comp_neg_X (n : ℕ) :
    (literalRhinPolynomial n ^ 2).comp (-X) = positiveRhinSquareInt n := by
  rw [Polynomial.pow_comp]
  unfold literalRhinPolynomial positiveRhinSquareInt
  rw [Polynomial.mul_comp, Polynomial.C_comp]
  rw [mul_pow]
  rw [literal_product_comp_neg_X_sq]
  congr 1
  simp only [← C_pow, ← pow_mul]

theorem coeff_comp_neg_X (P : ℤ[X]) (k : ℕ) :
    (P.comp (-X)).coeff k = P.coeff k * (-1 : ℤ) ^ k := by
  have h := Polynomial.comp_C_mul_X_coeff (p := P) (r := (-1 : ℤ)) (n := k)
  simpa only [C_neg, C_1, one_mul, neg_mul, one_mul] using h

/-- The archive's absolute-coefficient identity: `|coeff_k(P_n²)|` is `12^14`
times the `k`-th coefficient of the squared positive companion. -/
theorem literalRhinSquare_coeff_natAbs_eq (n k : ℕ) :
    Int.natAbs ((literalRhinPolynomial n ^ 2).coeff k) =
      (12 : ℕ) ^ 14 * (positiveRhinProduct n ^ 2).coeff k := by
  calc
    Int.natAbs ((literalRhinPolynomial n ^ 2).coeff k) =
        Int.natAbs
          (((literalRhinPolynomial n ^ 2).comp (-X)).coeff k) := by
      rw [coeff_comp_neg_X, Int.natAbs_mul, Int.natAbs_pow,
        Int.natAbs_neg, Int.natAbs_one, one_pow, mul_one]
    _ = Int.natAbs ((positiveRhinSquareInt n).coeff k) := by
      rw [literalRhinPolynomial_sq_comp_neg_X]
    _ = (12 : ℕ) ^ 14 * (positiveRhinProduct n ^ 2).coeff k := by
      unfold positiveRhinSquareInt
      rw [Polynomial.coeff_C_mul]
      rw [← Polynomial.map_pow, Polynomial.coeff_map]
      simp [Int.natAbs_mul]

/-- For a polynomial with natural coefficients and `x ≥ 0`,
`coeff_k(Q) x^k ≤ Q(x)`. -/
theorem natPoly_coeff_mul_pow_le_eval₂ (Q : ℕ[X]) (k : ℕ) {x : ℝ}
    (hx : 0 ≤ x) :
    (Q.coeff k : ℝ) * x ^ k ≤ Q.eval₂ (Nat.castRingHom ℝ) x := by
  rw [Polynomial.eval₂_eq_sum, Polynomial.sum_def]
  simp only [Nat.coe_castRingHom]
  by_cases hk : k ∈ Q.support
  · exact Finset.single_le_sum
      (f := fun e => (Q.coeff e : ℝ) * x ^ e)
      (fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _)) hk
  · rw [Polynomial.mem_support_iff, not_ne_iff] at hk
    rw [hk, Nat.cast_zero, zero_mul]
    exact Finset.sum_nonneg
      (fun i _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hx _))

theorem positiveRhinFactor_eval₂_rho :
    (positiveRhinFactor 0).eval₂ (Nat.castRingHom ℝ) (14 / 5) = 29 / 5 ∧
      (positiveRhinFactor 1).eval₂ (Nat.castRingHom ℝ) (14 / 5) = 24 / 5 ∧
      (positiveRhinFactor 2).eval₂ (Nat.castRingHom ℝ) (14 / 5) = 34 / 5 ∧
      (positiveRhinFactor 3).eval₂ (Nat.castRingHom ℝ) (14 / 5) = 26 ∧
      (positiveRhinFactor 4).eval₂ (Nat.castRingHom ℝ) (14 / 5) =
        14072 / 25 ∧
      (positiveRhinFactor 5).eval₂ (Nat.castRingHom ℝ) (14 / 5) =
        14884 / 25 := by
  have e0 : positiveRhinFactor 0 = X + C 3 := rfl
  have e1 : positiveRhinFactor 1 = X + C 2 := rfl
  have e2 : positiveRhinFactor 2 = X + C 4 := rfl
  have e3 : positiveRhinFactor 3 = C 5 * X + C 12 := rfl
  have e4 : positiveRhinFactor 4 = C 17 * X ^ 2 + C 102 * X + C 144 := rfl
  have e5 : positiveRhinFactor 5 = C 19 * X ^ 2 + C 108 * X + C 144 := rfl
  rw [e0, e1, e2, e3, e4, e5]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num

/-- The positive companion at `ρ = 14/5`, as an explicit six-factor product. -/
theorem positiveRhinProduct_eval₂_rho (n : ℕ) :
    (positiveRhinProduct n).eval₂ (Nat.castRingHom ℝ) (14 / 5) =
      (29 / 5 : ℝ) ^ literalRhinMultiplicity 0 n *
        (24 / 5 : ℝ) ^ literalRhinMultiplicity 1 n *
        (34 / 5 : ℝ) ^ literalRhinMultiplicity 2 n *
        (26 : ℝ) ^ literalRhinMultiplicity 3 n *
        (14072 / 25 : ℝ) ^ literalRhinMultiplicity 4 n *
        (14884 / 25 : ℝ) ^ literalRhinMultiplicity 5 n := by
  obtain ⟨h0, h1, h2, h3, h4, h5⟩ := positiveRhinFactor_eval₂_rho
  unfold positiveRhinProduct
  rw [Polynomial.eval₂_finsetProd, Fin.prod_univ_six]
  simp only [Polynomial.eval₂_pow]
  rw [h0, h1, h2, h3, h4, h5]

set_option exponentiation.threshold 2048 in
/-- The single rational certificate:
`(29/5)^705 (24/5)^553 (34/5)^448 26^110 (14072/25)^39 (14884/25)^55
 ≤ (63147/1250)^1000`; the margin is about `0.031` bits. -/
theorem rho_certificate :
    (29 / 5 : ℝ) ^ 705 * (24 / 5 : ℝ) ^ 553 * (34 / 5 : ℝ) ^ 448 *
        (26 : ℝ) ^ 110 * (14072 / 25 : ℝ) ^ 39 * (14884 / 25 : ℝ) ^ 55 ≤
      (63147 / 1250 : ℝ) ^ 1000 := by
  norm_num

/-- `P⁺_n(14/5) ≤ (63147/1250)^n`. -/
theorem positiveRhinProduct_eval₂_rho_le (n : ℕ) :
    (positiveRhinProduct n).eval₂ (Nat.castRingHom ℝ) (14 / 5) ≤
      (63147 / 1250 : ℝ) ^ n := by
  rw [positiveRhinProduct_eval₂_rho]
  have hm0 := literalRhinMultiplicity_upper n (0 : Fin 6)
  have hm1 := literalRhinMultiplicity_upper n (1 : Fin 6)
  have hm2 := literalRhinMultiplicity_upper n (2 : Fin 6)
  have hm3 := literalRhinMultiplicity_upper n (3 : Fin 6)
  have hm4 := literalRhinMultiplicity_upper n (4 : Fin 6)
  have hm5 := literalRhinMultiplicity_upper n (5 : Fin 6)
  simp only [literalRhinUpperExponent] at hm0 hm1 hm2 hm3 hm4 hm5
  have hp0 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 29 / 5) hm0
  have hp1 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 24 / 5) hm1
  have hp2 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 34 / 5) hm2
  have hp3 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 26) hm3
  have hp4 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 14072 / 25) hm4
  have hp5 := pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 14884 / 25) hm5
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity)
    (by norm_num : (1000 : ℕ) ≠ 0)).mp
  calc
    ((29 / 5 : ℝ) ^ literalRhinMultiplicity 0 n *
        (24 / 5 : ℝ) ^ literalRhinMultiplicity 1 n *
        (34 / 5 : ℝ) ^ literalRhinMultiplicity 2 n *
        (26 : ℝ) ^ literalRhinMultiplicity 3 n *
        (14072 / 25 : ℝ) ^ literalRhinMultiplicity 4 n *
        (14884 / 25 : ℝ) ^ literalRhinMultiplicity 5 n) ^ 1000 =
      (29 / 5 : ℝ) ^ (1000 * literalRhinMultiplicity 0 n) *
        (24 / 5 : ℝ) ^ (1000 * literalRhinMultiplicity 1 n) *
        (34 / 5 : ℝ) ^ (1000 * literalRhinMultiplicity 2 n) *
        (26 : ℝ) ^ (1000 * literalRhinMultiplicity 3 n) *
        (14072 / 25 : ℝ) ^ (1000 * literalRhinMultiplicity 4 n) *
        (14884 / 25 : ℝ) ^ (1000 * literalRhinMultiplicity 5 n) := by
      simp only [mul_pow, ← pow_mul, Nat.mul_comm]
    _ ≤ (29 / 5 : ℝ) ^ (705 * n) * (24 / 5 : ℝ) ^ (553 * n) *
        (34 / 5 : ℝ) ^ (448 * n) * (26 : ℝ) ^ (110 * n) *
        (14072 / 25 : ℝ) ^ (39 * n) * (14884 / 25 : ℝ) ^ (55 * n) := by
      refine mul_le_mul ?_ hp5 (by positivity) (by positivity)
      refine mul_le_mul ?_ hp4 (by positivity) (by positivity)
      refine mul_le_mul ?_ hp3 (by positivity) (by positivity)
      refine mul_le_mul ?_ hp2 (by positivity) (by positivity)
      exact mul_le_mul hp0 hp1 (by positivity) (by positivity)
    _ = ((29 / 5 : ℝ) ^ 705 * (24 / 5 : ℝ) ^ 553 * (34 / 5 : ℝ) ^ 448 *
        (26 : ℝ) ^ 110 * (14072 / 25 : ℝ) ^ 39 *
        (14884 / 25 : ℝ) ^ 55) ^ n := by
      simp only [mul_pow, pow_mul]
    _ ≤ ((63147 / 1250 : ℝ) ^ 1000) ^ n :=
      pow_le_pow_left₀ (by positivity) rho_certificate n
    _ = ((63147 / 1250 : ℝ) ^ n) ^ 1000 := by
      rw [← pow_mul, ← pow_mul, Nat.mul_comm]

/-- **The ρ-coefficient bound.**  For `k ≥ 2n`,
`coeff_k((P⁺_n)²) ≤ (9021/500)^(2n)`. -/
theorem positiveRhinProduct_sq_coeff_le (n k : ℕ) (hk : 2 * n ≤ k) :
    ((positiveRhinProduct n ^ 2).coeff k : ℝ) ≤ (9021 / 500 : ℝ) ^ (2 * n) := by
  have h1 := natPoly_coeff_mul_pow_le_eval₂ (positiveRhinProduct n ^ 2) k
    (by norm_num : (0 : ℝ) ≤ 14 / 5)
  rw [Polynomial.eval₂_pow] at h1
  have hE := positiveRhinProduct_eval₂_rho_le n
  have hE0 : 0 ≤ (positiveRhinProduct n).eval₂ (Nat.castRingHom ℝ) (14 / 5) := by
    rw [positiveRhinProduct_eval₂_rho]
    positivity
  have h3 :
      ((positiveRhinProduct n).eval₂ (Nat.castRingHom ℝ) (14 / 5)) ^ 2 ≤
        ((63147 / 1250 : ℝ) ^ n) ^ 2 :=
    pow_le_pow_left₀ hE0 hE 2
  have h4 : (14 / 5 : ℝ) ^ (2 * n) ≤ (14 / 5 : ℝ) ^ k :=
    pow_le_pow_right₀ (by norm_num) hk
  have h5 : ((63147 / 1250 : ℝ) ^ n) ^ 2 =
      (9021 / 500 : ℝ) ^ (2 * n) * (14 / 5 : ℝ) ^ (2 * n) := by
    rw [← pow_mul, ← mul_pow, Nat.mul_comm n 2]
    norm_num
  have hc0 : (0 : ℝ) ≤ ((positiveRhinProduct n ^ 2).coeff k : ℝ) :=
    Nat.cast_nonneg _
  have h6 :
      ((positiveRhinProduct n ^ 2).coeff k : ℝ) * (14 / 5 : ℝ) ^ (2 * n) ≤
        (9021 / 500 : ℝ) ^ (2 * n) * (14 / 5 : ℝ) ^ (2 * n) := by
    calc
      ((positiveRhinProduct n ^ 2).coeff k : ℝ) * (14 / 5 : ℝ) ^ (2 * n) ≤
          ((positiveRhinProduct n ^ 2).coeff k : ℝ) * (14 / 5 : ℝ) ^ k :=
        mul_le_mul_of_nonneg_left h4 hc0
      _ ≤ ((positiveRhinProduct n).eval₂ (Nat.castRingHom ℝ) (14 / 5)) ^ 2 :=
        h1
      _ ≤ ((63147 / 1250 : ℝ) ^ n) ^ 2 := h3
      _ = (9021 / 500 : ℝ) ^ (2 * n) * (14 / 5 : ℝ) ^ (2 * n) := h5
  exact le_of_mul_le_mul_right h6 (by positivity)

/-- `|coeff_k(P_n²)| ≤ 12^14 (9021/500)^(2n)` for `k ≥ 2n`. -/
theorem literalRhinSquare_coeff_natAbs_le_rho (n k : ℕ) (hk : 2 * n ≤ k) :
    (Int.natAbs ((literalRhinPolynomial n ^ 2).coeff k) : ℝ) ≤
      (12 : ℝ) ^ 14 * (9021 / 500 : ℝ) ^ (2 * n) := by
  rw [literalRhinSquare_coeff_natAbs_eq, Nat.cast_mul, Nat.cast_pow,
    Nat.cast_ofNat]
  have h12 : (0 : ℝ) ≤ (12 : ℝ) ^ 14 := by norm_num
  exact mul_le_mul_of_nonneg_left (positiveRhinProduct_sq_coeff_le n k hk) h12

theorem three_pow_scale_mul_rho (n : ℕ) :
    (3 : ℝ) ^ literalRhinSquareScale n * (9021 / 500 : ℝ) ^ (2 * n) =
      9 * ((27063 / 500 : ℝ) ^ 2) ^ n := by
  calc
    (3 : ℝ) ^ literalRhinSquareScale n * (9021 / 500 : ℝ) ^ (2 * n) =
        (3 : ℝ) ^ 2 * (((3 : ℝ) ^ 2) ^ n * ((9021 / 500 : ℝ) ^ 2) ^ n) := by
      rw [literalRhinSquareScale, pow_add, pow_mul, pow_mul]
      ring
    _ = (3 : ℝ) ^ 2 * ((3 : ℝ) ^ 2 * (9021 / 500 : ℝ) ^ 2) ^ n := by
      rw [mul_pow]
    _ = 9 * ((27063 / 500 : ℝ) ^ 2) ^ n := by
      norm_num

/-- **Row denominators at growth `(27063/500)^2`**, given any base-`3`
range-LCM bound. -/
theorem literalRhinSquareRows_denominator_le_rho
    (hLCM : ∀ N : ℕ, rangeLCM N ≤ 3 ^ N) (n : ℕ) (j : Fin 3) :
    |((literalRhinSquareRows n j).denominator : ℝ)| ≤
      (1296 * ((12 : ℝ) ^ 7) ^ 2) * ((27063 / 500 : ℝ) ^ 2) ^ n := by
  have hDen : (literalRhinSquareRows n j).denominator =
      (rangeLCM (literalRhinSquareScale n) : ℤ) *
        (literalRhinSquareShiftPolynomial n j).coeff
          (literalRhinSquareScale n) := rfl
  rw [hDen, literalRhinSquareShiftPolynomial_coeff_at_scale]
  have hj : 2 * n ≤ literalRhinSquareScale n - (j : ℕ) := by
    have := j.isLt
    simp only [literalRhinSquareScale]
    omega
  have hC := literalRhinSquare_coeff_natAbs_le_rho n _ hj
  have hN : (rangeLCM (literalRhinSquareScale n) : ℝ) ≤
      (3 : ℝ) ^ literalRhinSquareScale n := by
    exact_mod_cast hLCM (literalRhinSquareScale n)
  have hAbs :
      |(((literalRhinPolynomial n ^ 2).coeff
          (literalRhinSquareScale n - (j : ℕ)) : ℤ) : ℝ)| =
        (Int.natAbs ((literalRhinPolynomial n ^ 2).coeff
          (literalRhinSquareScale n - (j : ℕ))) : ℝ) := by
    rw [← Int.cast_abs, ← Nat.cast_natAbs]
  push_cast
  rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _),
    abs_of_pos (by norm_num : (0 : ℝ) < 144), hAbs]
  calc
    (rangeLCM (literalRhinSquareScale n) : ℝ) *
        (144 * (Int.natAbs ((literalRhinPolynomial n ^ 2).coeff
          (literalRhinSquareScale n - (j : ℕ))) : ℝ)) ≤
        (3 : ℝ) ^ literalRhinSquareScale n *
          (144 * ((12 : ℝ) ^ 14 * (9021 / 500 : ℝ) ^ (2 * n))) :=
      mul_le_mul hN (mul_le_mul_of_nonneg_left hC (by norm_num))
        (by positivity) (by positivity)
    _ = 144 * (12 : ℝ) ^ 14 *
        ((3 : ℝ) ^ literalRhinSquareScale n * (9021 / 500 : ℝ) ^ (2 * n)) := by
      ring
    _ = (1296 * ((12 : ℝ) ^ 7) ^ 2) * ((27063 / 500 : ℝ) ^ 2) ^ n := by
      rw [three_pow_scale_mul_rho]
      ring

end

end RhinExplicit
end Collatz
