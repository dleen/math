import Langlands.EisensteinThetaSeries
import Langlands.ThetaShiftedAnalytic
import Langlands.DiscriminantTheta
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.NumberTheory.ModularForms.JacobiTheta.TwoVariable
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-!
# Transformation of the Eisenstein binary theta function

The coordinates below diagonalize `a² - ab + b²` on the even and odd
cosets of the second coordinate.  The transformed formula is obtained from
Mathlib's one-dimensional Jacobi functional equation.
-/

noncomputable section

open Complex
open scoped Real UpperHalfPlane BigOperators MatrixGroups Matrix ModularForm

namespace Langlands.ThetaModularTransform

open Langlands.EisensteinThetaSeries

/-- The lightweight analytic theta is definitionally the existing literal
Eisenstein theta, with no change to its weight or normalization. -/
theorem analyticTheta_eq_eisensteinTheta (w : ℤ × ℤ → ℂ) (τ : ℍ) :
    ThetaShiftedAnalytic.theta w τ = EisensteinThetaSeries.theta w τ := rfl

/-- The shifted analytic series factors through the original lattice sum. -/
theorem shiftedTheta_eq_eisensteinTheta (a b : ℂ) (τ : ℍ) :
    ThetaShiftedAnalytic.shiftedTheta a b τ =
      cexp (2 * π * I * (τ : ℂ) * (a ^ 2 - a * b + b ^ 2)) *
        theta (ThetaShiftedAnalytic.complexWeight
          ((τ : ℂ) * (2 * a - b)) ((τ : ℂ) * (2 * b - a))) τ := by
  rw [ThetaShiftedAnalytic.shiftedTheta_eq, analyticTheta_eq_eisensteinTheta]

/-- The quadratic form is the actual complex norm on the Eisenstein plane,
including real translates of lattice coordinates. -/
theorem norm_eisenstein_coordinates (x y : ℝ) :
    ‖(x : ℂ) + (y : ℂ) * Cell.complexZeta‖ ^ 2 = x ^ 2 - x * y + y ^ 2 := by
  rw [Complex.sq_norm]
  apply Complex.ofReal_injective
  rw [Complex.normSq_eq_conj_mul_self]
  simp only [map_add, map_mul, Complex.conj_ofReal, Cell.conj_complexZeta,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
  linear_combination (x : ℂ) * (y : ℂ) * Cell.complexZeta_relation +
    (y : ℂ) ^ 2 * Cell.zeta_cube Cell.complexZeta Cell.complexZeta_relation

/-- For real shifts, the independent analytic definition is exactly the
translated norm theta of the literal Eisenstein plane in `ℂ`. -/
theorem shiftedTheta_real_is_eisenstein (a b : ℝ) (τ : ℍ) :
    ThetaShiftedAnalytic.shiftedTheta a b τ =
      ∑' u : ℤ × ℤ, cexp (2 * π * I *
        ((‖(((u.1 : ℝ) + a : ℝ) : ℂ) +
          (((u.2 : ℝ) + b : ℝ) : ℂ) * Cell.complexZeta‖ ^ 2 : ℝ) : ℂ) * (τ : ℂ)) := by
  unfold ThetaShiftedAnalytic.shiftedTheta
  apply tsum_congr
  intro u
  rw [norm_eisenstein_coordinates]
  congr 1
  push_cast
  ring

/-- Parametrize the Eisenstein lattice by the parity of its second coordinate. -/
def parityCoordinates : Fin 2 × (ℤ × ℤ) ≃ ℤ × ℤ where
  toFun u :=
    let ε : ℤ := u.1.val
    (u.2.2 + u.2.1 + ε, 2 * u.2.1 + ε)
  invFun u :=
    if u.2 % 2 = 0 then (0, (u.2 / 2, u.1 - u.2 / 2))
    else (1, (u.2 / 2, u.1 - u.2 / 2 - 1))
  left_inv := by
    rintro ⟨i, k, l⟩
    fin_cases i
    · simp
    · simp
      omega
  right_inv := by
    rintro ⟨a, b⟩
    dsimp
    split_ifs <;> simp <;> omega

/-- A unitary additive-character weight on the two lattice coordinates. -/
def additiveWeight (s t : ℝ) (u : ℤ × ℤ) : ℂ :=
  cexp (((2 * π * (s * u.1 + t * u.2) : ℝ) : ℂ) * I)

theorem norm_additiveWeight (s t : ℝ) (u : ℤ × ℤ) : ‖additiveWeight s t u‖ = 1 := by
  exact Complex.norm_exp_ofReal_mul_I _

private theorem even_term (s t : ℝ) (τ : ℂ) (k l : ℤ) :
    additiveWeight s t (parityCoordinates (0, (k, l))) *
        thetaTerm (parityCoordinates (0, (k, l))) τ =
      jacobiTheta₂_term l s (2 * τ) * jacobiTheta₂_term k (s + 2 * t) (6 * τ) := by
  simp only [additiveWeight, thetaTerm, binaryNorm, parityCoordinates, Equiv.coe_fn_mk,
    Fin.val_zero, Int.natCast_zero, add_zero, jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem odd_term (s t : ℝ) (τ : ℂ) (k l : ℤ) :
    additiveWeight s t (parityCoordinates (1, (k, l))) *
        thetaTerm (parityCoordinates (1, (k, l))) τ =
      cexp (2 * π * I * (τ + s + t)) * jacobiTheta₂_term l (s + τ) (2 * τ) *
        jacobiTheta₂_term k (s + 2 * t + 3 * τ) (6 * τ) := by
  simp only [additiveWeight, thetaTerm, binaryNorm, parityCoordinates, Equiv.coe_fn_mk,
    Fin.val_one, Int.natCast_one, jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Inverted form of Mathlib's two-variable Jacobi functional equation. -/
theorem jacobi_inverse (z τ : ℂ) (hτ : τ ≠ 0) :
    jacobiTheta₂ z (-1 / τ) = (-I * τ) ^ (1 / 2 : ℂ) *
      cexp (π * I * τ * z ^ 2) * jacobiTheta₂ (τ * z) τ := by
  have hs : (-I * τ) ^ (1 / 2 : ℂ) ≠ 0 :=
    Complex.cpow_ne_zero_iff.mpr <| Or.inl (mul_ne_zero (neg_ne_zero.mpr I_ne_zero) hτ)
  have harg : τ * z / τ = z := by field_simp
  have hex : -π * I * (τ * z) ^ 2 / τ = -(π * I * τ * z ^ 2) := by field_simp
  have h := jacobiTheta₂_functional_equation (τ * z) τ
  rw [harg, hex] at h
  have he : cexp (π * I * τ * z ^ 2) * cexp (-(π * I * τ * z ^ 2)) = 1 := by
    rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  calc
    jacobiTheta₂ z (-1 / τ) =
        (((-I * τ) ^ (1 / 2 : ℂ) * ((-I * τ) ^ (1 / 2 : ℂ))⁻¹) *
          (cexp (π * I * τ * z ^ 2) * cexp (-(π * I * τ * z ^ 2)))) *
            jacobiTheta₂ z (-1 / τ) := by rw [mul_inv_cancel₀ hs, he]; simp
    _ = (-I * τ) ^ (1 / 2 : ℂ) * cexp (π * I * τ * z ^ 2) *
        ((1 / (-I * τ) ^ (1 / 2 : ℂ)) * cexp (-(π * I * τ * z ^ 2)) *
          jacobiTheta₂ z (-1 / τ)) := by ring
    _ = _ := by rw [← h]

private theorem cpow_real_mul (r : ℝ) (hr : 0 < r) (z : ℂ) (hz : z ≠ 0) (s : ℂ) :
    ((r : ℂ) * z) ^ s = (r : ℂ) ^ s * z ^ s := by
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') hz),
    Complex.cpow_def_of_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne'),
    Complex.cpow_def_of_ne_zero hz, Complex.log_ofReal_mul hr hz, add_mul, Complex.exp_add,
    Complex.ofReal_log hr.le]

/-- The two principal square roots combine to an honest linear weight-one
factor; the argument avoids any branch choice beyond Mathlib's `cpow`. -/
theorem squareRootFactor (τ : ℂ) (hτ : τ ≠ 0) :
    (-I * (τ / 2)) ^ (1 / 2 : ℂ) * (-I * (τ / 6)) ^ (1 / 2 : ℂ) =
      (3 : ℂ) ^ (1 / 2 : ℂ) / 6 * (-I * τ) := by
  let v : ℂ := -I * (τ / 6)
  have hv : v ≠ 0 := mul_ne_zero (neg_ne_zero.mpr I_ne_zero)
    (div_ne_zero hτ (by norm_num))
  have hv2 : v ^ (1 / 2 : ℂ) * v ^ (1 / 2 : ℂ) = v := by
    rw [← Complex.cpow_add _ _ hv]
    norm_num
  have hs : -I * (τ / 2) = (3 : ℂ) * v := by dsimp [v]; ring
  rw [hs]
  change (((3 : ℝ) : ℂ) * v) ^ (1 / 2 : ℂ) * v ^ (1 / 2 : ℂ) = _
  rw [cpow_real_mul 3 (by norm_num) v hv]
  simp only [Complex.ofReal_ofNat]
  calc
    _ = (3 : ℂ) ^ (1 / 2 : ℂ) * (v ^ (1 / 2 : ℂ) * v ^ (1 / 2 : ℂ)) := by ring
    _ = (3 : ℂ) ^ (1 / 2 : ℂ) * v := by rw [hv2]
    _ = _ := by dsimp [v]; ring

/-- The parity-diagonal expression for a binary theta function with
additive characters in its two integral coordinates. -/
def jacobiProduct (s t τ : ℂ) : ℂ :=
  jacobiTheta₂ s (2 * τ) * jacobiTheta₂ (s + 2 * t) (6 * τ) +
    cexp (2 * π * I * (τ + s + t)) *
      jacobiTheta₂ (s + τ) (2 * τ) * jacobiTheta₂ (s + 2 * t + 3 * τ) (6 * τ)

/-- The two parity components of the transformed, shifted dual lattice. -/
def dualJacobiProduct (s t τ : ℂ) : ℂ :=
  jacobiTheta₂ (τ * s / 2) (τ / 2) *
      jacobiTheta₂ (τ * (s + 2 * t) / 6) (τ / 6) +
    jacobiTheta₂ (τ * s / 2 - 1 / 2) (τ / 2) *
      jacobiTheta₂ (τ * (s + 2 * t) / 6 - 1 / 2) (τ / 6)

/-- The shifted dual Gaussian kernel occurring in the S transform. -/
def dualKernel (s t τ : ℂ) : ℂ :=
  cexp (π * I * τ * (s ^ 2 / 2 + (s + 2 * t) ^ 2 / 6)) *
    dualJacobiProduct s t τ

private theorem jacobi_add_integer_periods (z τ : ℂ) (m n : ℤ) :
    jacobiTheta₂ (z + m) (τ + 2 * n) = jacobiTheta₂ z τ := by
  have hleft : Function.Periodic (fun x : ℂ => jacobiTheta₂ x τ) 1 :=
    fun x => jacobiTheta₂_add_left x τ
  have hright : Function.Periodic (fun x : ℂ => jacobiTheta₂ (z + m) x) 2 :=
    fun x => jacobiTheta₂_add_right (z + m) x
  calc
    _ = jacobiTheta₂ (z + m) τ := by simpa [mul_comm] using (hright.int_mul n) τ
    _ = _ := by simpa using (hleft.int_mul m) z

private theorem tsum_jacobi_products (z w τ σ : ℂ) (hτ : 0 < τ.im) (hσ : 0 < σ.im) :
    (∑' u : ℤ × ℤ, jacobiTheta₂_term u.2 z τ * jacobiTheta₂_term u.1 w σ) =
      jacobiTheta₂ z τ * jacobiTheta₂ w σ := by
  have hz := (summable_jacobiTheta₂_term_iff z τ).mpr hτ
  have hw := (summable_jacobiTheta₂_term_iff w σ).mpr hσ
  calc
    _ = ∑' u : ℤ × ℤ, jacobiTheta₂_term u.1 z τ * jacobiTheta₂_term u.2 w σ :=
      (Equiv.prodComm ℤ ℤ).tsum_eq _
    _ = _ := by
      simpa only [jacobiTheta₂] using (tsum_mul_tsum_of_summable_norm hz.norm hw.norm).symm

/-- The Jacobi product is the literal weighted Eisenstein lattice sum. -/
theorem theta_eq_jacobiProduct (s t : ℝ) (τ : ℍ) :
    theta (additiveWeight s t) τ = jacobiProduct s t τ := by
  have h2 : 0 < (2 * (τ : ℂ)).im := by
    simpa using mul_pos (show (0 : ℝ) < 2 by norm_num) τ.im_pos
  have h6 : 0 < (6 * (τ : ℂ)).im := by
    simpa using mul_pos (show (0 : ℝ) < 6 by norm_num) τ.im_pos
  have hw : ∀ u, ‖additiveWeight s t u‖ ≤ 1 := by simp [norm_additiveWeight]
  have hs := summable_weighted_thetaTerm (additiveWeight s t) zero_le_one hw τ
  have hp : Summable (fun u : Fin 2 × (ℤ × ℤ) =>
      additiveWeight s t (parityCoordinates u) * thetaTerm (parityCoordinates u) τ) :=
    hs.comp_injective parityCoordinates.injective
  have heven : (∑' u : ℤ × ℤ, additiveWeight s t (parityCoordinates (0, u)) *
      thetaTerm (parityCoordinates (0, u)) τ) =
      jacobiTheta₂ s (2 * τ) * jacobiTheta₂ (s + 2 * t) (6 * τ) := by
    calc
      _ = ∑' u : ℤ × ℤ, jacobiTheta₂_term u.2 s (2 * τ) *
          jacobiTheta₂_term u.1 (s + 2 * t) (6 * τ) :=
        tsum_congr (fun u => even_term s t τ u.1 u.2)
      _ = _ := tsum_jacobi_products _ _ _ _ h2 h6
  have hodd : (∑' u : ℤ × ℤ, additiveWeight s t (parityCoordinates (1, u)) *
      thetaTerm (parityCoordinates (1, u)) τ) =
      cexp (2 * π * I * ((τ : ℂ) + s + t)) * jacobiTheta₂ (s + τ) (2 * τ) *
        jacobiTheta₂ (s + 2 * t + 3 * τ) (6 * τ) := by
    calc
      _ = ∑' u : ℤ × ℤ, cexp (2 * π * I * ((τ : ℂ) + s + t)) *
          (jacobiTheta₂_term u.2 (s + τ) (2 * τ) *
            jacobiTheta₂_term u.1 (s + 2 * t + 3 * τ) (6 * τ)) := by
          apply tsum_congr
          intro u
          rw [odd_term s t τ u.1 u.2]
          ring
      _ = cexp (2 * π * I * ((τ : ℂ) + s + t)) *
          (∑' u : ℤ × ℤ, jacobiTheta₂_term u.2 (s + τ) (2 * τ) *
            jacobiTheta₂_term u.1 (s + 2 * t + 3 * τ) (6 * τ)) := tsum_mul_left
      _ = _ := by rw [tsum_jacobi_products _ _ _ _ h2 h6]; ring
  calc
    theta (additiveWeight s t) τ = ∑' u : Fin 2 × (ℤ × ℤ),
        additiveWeight s t (parityCoordinates u) * thetaTerm (parityCoordinates u) τ :=
      (parityCoordinates.tsum_eq _).symm
    _ = ∑ i : Fin 2, ∑' u : ℤ × ℤ,
        additiveWeight s t (parityCoordinates (i, u)) * thetaTerm (parityCoordinates (i, u)) τ := by
      rw [hp.tsum_prod, tsum_fintype]
    _ = _ := by rw [Fin.sum_univ_two, heven, hodd]; rfl

/-- The explicit inversion law for both additive-character variables.
The square-root factors are the two one-dimensional Fourier normalizations. -/
theorem jacobiProduct_S (s t τ : ℂ) (hτ : τ ≠ 0) :
    jacobiProduct s t (-1 / τ) =
      (((-I * (τ / 2)) ^ (1 / 2 : ℂ)) * ((-I * (τ / 6)) ^ (1 / 2 : ℂ))) *
        cexp (π * I * τ * (s ^ 2 / 2 + (s + 2 * t) ^ 2 / 6)) *
          dualJacobiProduct s t τ := by
  have h2 : τ / 2 ≠ 0 := div_ne_zero hτ (by norm_num)
  have h6 : τ / 6 ≠ 0 := div_ne_zero hτ (by norm_num)
  have hs2 : 2 * (-1 / τ) = -1 / (τ / 2) := by field_simp
  have hs6 : 6 * (-1 / τ) = -1 / (τ / 6) := by field_simp
  have harg0a : (τ / 2) * s = τ * s / 2 := by ring
  have harg0b : (τ / 6) * (s + 2 * t) = τ * (s + 2 * t) / 6 := by ring
  have harg1 : (τ / 2) * (s + -1 / τ) = τ * s / 2 - 1 / 2 := by field_simp; ring
  have harg2 : (τ / 6) * (s + 2 * t + 3 * (-1 / τ)) =
      τ * (s + 2 * t) / 6 - 1 / 2 := by field_simp; ring
  have heven : cexp (π * I * (τ / 2) * s ^ 2) *
      cexp (π * I * (τ / 6) * (s + 2 * t) ^ 2) =
      cexp (π * I * τ * (s ^ 2 / 2 + (s + 2 * t) ^ 2 / 6)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  have hodd : cexp (2 * π * I * ((-1 / τ) + s + t)) *
      cexp (π * I * (τ / 2) * (s + -1 / τ) ^ 2) *
      cexp (π * I * (τ / 6) * (s + 2 * t + 3 * (-1 / τ)) ^ 2) =
      cexp (π * I * τ * (s ^ 2 / 2 + (s + 2 * t) ^ 2 / 6)) := by
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    field_simp
    ring
  unfold jacobiProduct dualJacobiProduct
  rw [hs2, hs6, jacobi_inverse s (τ / 2) h2,
    jacobi_inverse (s + 2 * t) (τ / 6) h6,
    jacobi_inverse (s + -1 / τ) (τ / 2) h2,
    jacobi_inverse (s + 2 * t + 3 * (-1 / τ)) (τ / 6) h6,
    harg0a, harg0b, harg1, harg2]
  calc
    _ = (((-I * (τ / 2)) ^ (1 / 2 : ℂ)) * ((-I * (τ / 6)) ^ (1 / 2 : ℂ))) *
        ((cexp (π * I * (τ / 2) * s ^ 2) *
            cexp (π * I * (τ / 6) * (s + 2 * t) ^ 2)) *
          (jacobiTheta₂ (τ * s / 2) (τ / 2) *
            jacobiTheta₂ (τ * (s + 2 * t) / 6) (τ / 6)) +
         (cexp (2 * π * I * ((-1 / τ) + s + t)) *
            cexp (π * I * (τ / 2) * (s + -1 / τ) ^ 2) *
            cexp (π * I * (τ / 6) * (s + 2 * t + 3 * (-1 / τ)) ^ 2)) *
          (jacobiTheta₂ (τ * s / 2 - 1 / 2) (τ / 2) *
            jacobiTheta₂ (τ * (s + 2 * t) / 6 - 1 / 2) (τ / 6))) := by ring
    _ = _ := by rw [heven, hodd]; ring

/-- The genuine weighted Eisenstein theta has the explicit inversion law
for every pair of real additive-character parameters. -/
theorem theta_additiveWeight_S (s t : ℝ) (τ : ℍ) :
    theta (additiveWeight s t) (ModularGroup.S • τ) =
      (((-I * ((τ : ℂ) / 2)) ^ (1 / 2 : ℂ)) *
        ((-I * ((τ : ℂ) / 6)) ^ (1 / 2 : ℂ))) *
        cexp (π * I * (τ : ℂ) * ((s : ℂ) ^ 2 / 2 + ((s : ℂ) + 2 * t) ^ 2 / 6)) *
          dualJacobiProduct s t τ := by
  rw [theta_eq_jacobiProduct, UpperHalfPlane.modular_S_smul]
  simpa only [inv_neg, neg_div, one_div] using jacobiProduct_S s t τ τ.ne_zero

/-- The same inversion law with the Fourier factor made linear in `τ`. -/
theorem theta_additiveWeight_weightOne_S (s t : ℝ) (τ : ℍ) :
    theta (additiveWeight s t) (ModularGroup.S • τ) =
      ((3 : ℂ) ^ (1 / 2 : ℂ) / 6 * (-I * (τ : ℂ))) *
        cexp (π * I * (τ : ℂ) * ((s : ℂ) ^ 2 / 2 + ((s : ℂ) + 2 * t) ^ 2 / 6)) *
          dualJacobiProduct s t τ := by
  rw [← squareRootFactor τ τ.ne_zero]
  exact theta_additiveWeight_S s t τ

/-- A finite Fourier combination of additive-character weights. -/
def finiteAdditiveWeight {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (s t : ι → ℝ) (u : ℤ × ℤ) : ℂ :=
  ∑ i, c i * additiveWeight (s i) (t i) u

/-- Finite Fourier combinations commute with the convergent lattice sum. -/
theorem theta_finiteAdditiveWeight {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (s t : ι → ℝ) (τ : ℍ) :
    theta (finiteAdditiveWeight c s t) τ =
      ∑ i, c i * theta (additiveWeight (s i) (t i)) τ := by
  classical
  have hs (i : ι) : Summable (fun u : ℤ × ℤ =>
      (c i * additiveWeight (s i) (t i) u) * thetaTerm u τ) := by
    have hw : ∀ u, ‖additiveWeight (s i) (t i) u‖ ≤ 1 := by simp [norm_additiveWeight]
    simpa only [mul_assoc] using
      (summable_weighted_thetaTerm (additiveWeight (s i) (t i)) zero_le_one hw τ).mul_left (c i)
  calc
    theta (finiteAdditiveWeight c s t) τ = ∑' u : ℤ × ℤ,
        ∑ i, (c i * additiveWeight (s i) (t i) u) * thetaTerm u τ := by
      apply tsum_congr
      intro u
      simp [finiteAdditiveWeight, Finset.sum_mul]
    _ = ∑ i, ∑' u : ℤ × ℤ, (c i * additiveWeight (s i) (t i) u) * thetaTerm u τ := by
      simpa using (Summable.tsum_finsetSum (s := Finset.univ) (fun i _ => hs i))
    _ = _ := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [theta, ← tsum_mul_left]
      apply tsum_congr
      intro u
      ring

/-- Exact inversion for any finite Fourier combination of additive weights. -/
theorem theta_finiteAdditiveWeight_S {ι : Type*} [Fintype ι]
    (c : ι → ℂ) (s t : ι → ℝ) (τ : ℍ) :
    theta (finiteAdditiveWeight c s t) (ModularGroup.S • τ) =
      ∑ i, c i * (((3 : ℂ) ^ (1 / 2 : ℂ) / 6 * (-I * (τ : ℂ))) *
        cexp (π * I * (τ : ℂ) * ((s i : ℂ) ^ 2 / 2 +
          ((s i : ℂ) + 2 * t i) ^ 2 / 6)) * dualJacobiProduct (s i) (t i) τ) := by
  rw [theta_finiteAdditiveWeight]
  simp only [theta_additiveWeight_weightOne_S]

section PeriodicWeights

variable (N : ℕ) [NeZero N]

private theorem dualJacobiProduct_rat_period (k l : ℤ) (τ : ℂ) :
    dualJacobiProduct ((k : ℂ) / N) ((l : ℂ) / N) (τ + 12 * (N : ℂ) ^ 2) =
      dualJacobiProduct ((k : ℂ) / N) ((l : ℂ) / N) τ := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  let s : ℂ := (k : ℂ) / N
  let t : ℂ := (l : ℂ) / N
  let Δ : ℂ := 12 * (N : ℂ) ^ 2
  let p : ℤ := 6 * (N : ℤ) * k
  let q : ℤ := 2 * (N : ℤ) * (k + 2 * l)
  let r : ℤ := 3 * (N : ℤ) ^ 2
  let v : ℤ := (N : ℤ) ^ 2
  have hz1 : (τ + Δ) * s / 2 = τ * s / 2 + p := by
    dsimp [s, Δ, p]
    push_cast
    field_simp
    ring
  have hz2 : (τ + Δ) * (s + 2 * t) / 6 = τ * (s + 2 * t) / 6 + q := by
    dsimp [s, t, Δ, q]
    push_cast
    field_simp
    ring
  have hz1' : (τ + Δ) * s / 2 - 1 / 2 = (τ * s / 2 - 1 / 2) + p := by
    rw [hz1]
    ring
  have hz2' : (τ + Δ) * (s + 2 * t) / 6 - 1 / 2 =
      (τ * (s + 2 * t) / 6 - 1 / 2) + q := by
    rw [hz2]
    ring
  have hτ1 : (τ + Δ) / 2 = τ / 2 + 2 * r := by dsimp [Δ, r]; push_cast; ring
  have hτ2 : (τ + Δ) / 6 = τ / 6 + 2 * v := by dsimp [Δ, v]; push_cast; ring
  change dualJacobiProduct s t (τ + Δ) = dualJacobiProduct s t τ
  unfold dualJacobiProduct
  rw [hz1', hz2', hz1, hz2, hτ1, hτ2,
    jacobi_add_integer_periods (τ * s / 2) (τ / 2) p r,
    jacobi_add_integer_periods (τ * (s + 2 * t) / 6) (τ / 6) q v,
    jacobi_add_integer_periods (τ * s / 2 - 1 / 2) (τ / 2) p r,
    jacobi_add_integer_periods (τ * (s + 2 * t) / 6 - 1 / 2) (τ / 6) q v]

/-- The shifted dual kernel has the explicit common period `12 N²` for
all additive-character frequencies of denominator `N`. -/
theorem dualKernel_rat_period (k l : ℤ) (τ : ℂ) :
    dualKernel ((k : ℂ) / N) ((l : ℂ) / N) (τ + 12 * (N : ℂ) ^ 2) =
      dualKernel ((k : ℂ) / N) ((l : ℂ) / N) τ := by
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  have hphase : π * I * (τ + 12 * (N : ℂ) ^ 2) *
      (((k : ℂ) / N) ^ 2 / 2 + (((k : ℂ) / N) + 2 * ((l : ℂ) / N)) ^ 2 / 6) =
      π * I * τ * (((k : ℂ) / N) ^ 2 / 2 +
        (((k : ℂ) / N) + 2 * ((l : ℂ) / N)) ^ 2 / 6) +
          ((3 * k ^ 2 + (k + 2 * l) ^ 2 : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    field_simp
    ring
  have he : cexp (π * I * (τ + 12 * (N : ℂ) ^ 2) *
      (((k : ℂ) / N) ^ 2 / 2 + (((k : ℂ) / N) + 2 * ((l : ℂ) / N)) ^ 2 / 6)) =
      cexp (π * I * τ * (((k : ℂ) / N) ^ 2 / 2 +
        (((k : ℂ) / N) + 2 * ((l : ℂ) / N)) ^ 2 / 6)) := by
    rw [hphase, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  unfold dualKernel
  rw [he, dualJacobiProduct_rat_period N k l τ]

/-- A weight depending only on the two integral coordinates modulo `N`. -/
def periodicWeight (w : ZMod N → ZMod N → ℂ) (u : ℤ × ℤ) : ℂ :=
  w u.1 u.2

/-- The unnormalized two-dimensional discrete Fourier transform. -/
def dftTwo (w : ZMod N → ZMod N → ℂ) (k l : ZMod N) : ℂ :=
  ZMod.dft (fun y => ZMod.dft (fun x => w x y) k) l

/-- Coefficients in the positive-character Fourier expansion. -/
def fourierCoefficient (w : ZMod N → ZMod N → ℂ) (kl : ZMod N × ZMod N) : ℂ :=
  (N : ℂ)⁻¹ * (N : ℂ)⁻¹ * dftTwo N w kl.1 kl.2

def frequencyFirst (kl : ZMod N × ZMod N) : ℝ := (kl.1.val : ℝ) / N
def frequencySecond (kl : ZMod N × ZMod N) : ℝ := (kl.2.val : ℝ) / N

/-- The finite dual kernel after two-dimensional Fourier inversion. -/
def transformedPeriodicKernel (w : ZMod N → ZMod N → ℂ) (τ : ℂ) : ℂ :=
  ∑ kl : ZMod N × ZMod N, fourierCoefficient N w kl *
    dualKernel (frequencyFirst N kl) (frequencySecond N kl) τ

/-- Every Fourier component has the same explicit translation period. -/
theorem transformedPeriodicKernel_period (w : ZMod N → ZMod N → ℂ) (τ : ℂ) :
    transformedPeriodicKernel N w (τ + 12 * (N : ℂ) ^ 2) =
      transformedPeriodicKernel N w τ := by
  unfold transformedPeriodicKernel
  apply Finset.sum_congr rfl
  rintro ⟨k, l⟩ hkl
  simp only [frequencyFirst, frequencySecond, Complex.ofReal_div, Complex.ofReal_natCast]
  simpa only [Int.cast_natCast] using congrArg (fourierCoefficient N w (k, l) * ·)
    (dualKernel_rat_period N k.val l.val τ)

/-- The analytic additive weight agrees with the canonical finite character. -/
theorem additiveWeight_eq_stdAddChar (k l : ZMod N) (u : ℤ × ℤ) :
    additiveWeight (frequencyFirst N (k, l)) (frequencySecond N (k, l)) u =
      ZMod.stdAddChar ((u.1 : ZMod N) * k + (u.2 : ZMod N) * l) := by
  have hmod : (u.1 : ZMod N) * k + (u.2 : ZMod N) * l =
      ((u.1 * (k.val : ℤ) + u.2 * (l.val : ℤ) : ℤ) : ZMod N) := by
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hmod, ZMod.stdAddChar_coe]
  unfold additiveWeight frequencyFirst frequencySecond
  congr 1
  push_cast
  have hN : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne N)
  field_simp

/-- Two successive Mathlib discrete Fourier inversions recover every weight. -/
theorem dftTwo_reconstruct (w : ZMod N → ZMod N → ℂ) (a b : ZMod N) :
    w a b = ∑ kl : ZMod N × ZMod N,
      fourierCoefficient N w kl * ZMod.stdAddChar (a * kl.1 + b * kl.2) := by
  have invA (y : ZMod N) : w a y = (N : ℂ)⁻¹ *
      ∑ k : ZMod N, ZMod.stdAddChar (k * a) * ZMod.dft (fun x => w x y) k := by
    have hh := congrFun ((ZMod.dft (N := N)).symm_apply_apply (fun x => w x y)) a
    simpa only [ZMod.invDFT_apply, smul_eq_mul] using hh.symm
  have invB (k : ZMod N) : ZMod.dft (fun x => w x b) k = (N : ℂ)⁻¹ *
      ∑ l : ZMod N, ZMod.stdAddChar (l * b) * dftTwo N w k l := by
    have hh := congrFun ((ZMod.dft (N := N)).symm_apply_apply
      (fun y => ZMod.dft (fun x => w x y) k)) b
    simpa only [ZMod.invDFT_apply, smul_eq_mul, dftTwo] using hh.symm
  rw [Fintype.sum_prod_type]
  calc
    w a b = (N : ℂ)⁻¹ * ∑ k : ZMod N,
        ZMod.stdAddChar (k * a) * ZMod.dft (fun x => w x b) k := invA b
    _ = (N : ℂ)⁻¹ * ∑ k : ZMod N, ZMod.stdAddChar (k * a) *
        ((N : ℂ)⁻¹ * ∑ l : ZMod N, ZMod.stdAddChar (l * b) * dftTwo N w k l) := by
      congr 1
      apply Finset.sum_congr rfl
      intro k hk
      rw [invB k]
    _ = ∑ k : ZMod N, ∑ l : ZMod N,
        fourierCoefficient N w (k, l) * ZMod.stdAddChar (a * k + b * l) := by
      simp only [fourierCoefficient, AddChar.map_add_eq_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro k hk
      apply Finset.sum_congr rfl
      intro l hl
      rw [mul_comm a k, mul_comm b l]
      ring

/-- Every weight periodic in both coordinates is a finite additive Fourier sum. -/
theorem periodicWeight_eq_fourier (w : ZMod N → ZMod N → ℂ) :
    periodicWeight N w = finiteAdditiveWeight (fourierCoefficient N w)
      (frequencyFirst N) (frequencySecond N) := by
  funext u
  unfold periodicWeight finiteAdditiveWeight
  rw [dftTwo_reconstruct N w (u.1 : ZMod N) (u.2 : ZMod N)]
  apply Finset.sum_congr rfl
  rintro ⟨k, l⟩ hkl
  rw [additiveWeight_eq_stdAddChar N k l u]

/-- The literal weighted Eisenstein theta has an explicit weight-one
inversion law for every weight periodic modulo a nonzero `N`. -/
theorem theta_periodicWeight_S (w : ZMod N → ZMod N → ℂ) (τ : ℍ) :
    theta (periodicWeight N w) (ModularGroup.S • τ) =
      ∑ kl : ZMod N × ZMod N, fourierCoefficient N w kl *
        (((3 : ℂ) ^ (1 / 2 : ℂ) / 6 * (-I * (τ : ℂ))) *
          cexp (π * I * (τ : ℂ) *
            ((frequencyFirst N kl : ℂ) ^ 2 / 2 +
              ((frequencyFirst N kl : ℂ) + 2 * frequencySecond N kl) ^ 2 / 6)) *
            dualJacobiProduct (frequencyFirst N kl) (frequencySecond N kl) τ) := by
  rw [periodicWeight_eq_fourier N w]
  exact theta_finiteAdditiveWeight_S (fourierCoefficient N w)
    (frequencyFirst N) (frequencySecond N) τ

/-- The weight-one S transform, factored as a scalar times its finite dual
Fourier kernel. -/
theorem theta_periodicWeight_S_kernel (w : ZMod N → ZMod N → ℂ) (τ : ℍ) :
    theta (periodicWeight N w) (ModularGroup.S • τ) =
      ((3 : ℂ) ^ (1 / 2 : ℂ) / 6 * (-I * (τ : ℂ))) *
        transformedPeriodicKernel N w τ := by
  rw [theta_periodicWeight_S, transformedPeriodicKernel, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro kl hkl
  unfold dualKernel
  ring

/-- At the discriminant scale, each Fourier mode is an explicit translated
theta of `M ℤ²`; this retains every mode, without a support assumption. -/
theorem transformedPeriodicKernel_eq_cosets (M : ℕ) [NeZero M]
    (w : ZMod N → ZMod N → ℂ) (τ : ℍ) :
    transformedPeriodicKernel N w (ThetaShiftedAnalytic.tripleScaleUp M τ) =
      2 * ∑ kl : ZMod N × ZMod N, fourierCoefficient N w kl *
        ThetaShiftedAnalytic.cosetTheta M
          ((M : ℂ) * ((frequencyFirst N kl : ℂ) + frequencySecond N kl))
          ((M : ℂ) * (frequencyFirst N kl : ℂ)) τ := by
  unfold transformedPeriodicKernel
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro kl hkl
  have h := ThetaShiftedAnalytic.dualKernel_eq_scaledCoset M
    (frequencyFirst N kl) (frequencySecond N kl) τ
  change dualKernel (frequencyFirst N kl) (frequencySecond N kl)
    (ThetaShiftedAnalytic.tripleScaleUp M τ) = _ at h
  rw [h]
  ring

/-- The exact S action after scaling, as a finite sum of genuine translated
Eisenstein lattice theta functions. -/
theorem theta_periodicWeight_S_cosets (M : ℕ) [NeZero M]
    (w : ZMod N → ZMod N → ℂ) (τ : ℍ) :
    theta (periodicWeight N w) (ModularGroup.S • ThetaShiftedAnalytic.tripleScaleUp M τ) =
      ((3 : ℂ) ^ (1 / 2 : ℂ) * (M : ℂ) ^ 2 * (-I * (τ : ℂ))) *
        ∑ kl : ZMod N × ZMod N, fourierCoefficient N w kl *
          ThetaShiftedAnalytic.cosetTheta M
            ((M : ℂ) * ((frequencyFirst N kl : ℂ) + frequencySecond N kl))
            ((M : ℂ) * (frequencyFirst N kl : ℂ)) τ := by
  rw [theta_periodicWeight_S_kernel, transformedPeriodicKernel_eq_cosets,
    ThetaShiftedAnalytic.coe_tripleScaleUp]
  ring

/-- A second explicit weight-one transformation: for `M = 12 N²`, this is
the lower-unipotent action `τ ↦ τ / (1 - Mτ)`. -/
theorem theta_periodicWeight_lowerUnipotent (w : ZMod N → ZMod N → ℂ) (τ : ℍ) :
    theta (periodicWeight N w)
        (ModularGroup.S • ((12 * (N : ℝ) ^ 2) +ᵥ (ModularGroup.S • τ))) =
      (1 - (12 * (N : ℂ) ^ 2) * (τ : ℂ)) * theta (periodicWeight N w) τ := by
  let σ : ℍ := ModularGroup.S • τ
  let σM : ℍ := (12 * (N : ℝ) ^ 2) +ᵥ σ
  have hσ : (σ : ℂ) = -(τ : ℂ)⁻¹ := by
    change (↑(ModularGroup.S • τ) : ℂ) = -(τ : ℂ)⁻¹
    rw [UpperHalfPlane.modular_S_smul]
    simp [inv_neg]
  have hS2 : ModularGroup.S • σ = τ := by
    apply UpperHalfPlane.ext
    rw [UpperHalfPlane.modular_S_smul]
    change (-(σ : ℂ))⁻¹ = (τ : ℂ)
    rw [hσ]
    simp
  have hσM : (σM : ℂ) = (σ : ℂ) + 12 * (N : ℂ) ^ 2 := by
    rw [show σM = (12 * (N : ℝ) ^ 2) +ᵥ σ from rfl, UpperHalfPlane.coe_vadd]
    push_cast
    ring
  have hper : transformedPeriodicKernel N w σM = transformedPeriodicKernel N w σ := by
    rw [hσM]
    exact transformedPeriodicKernel_period N w σ
  have hbase := theta_periodicWeight_S_kernel N w σ
  have hnew := theta_periodicWeight_S_kernel N w σM
  have hbase' : theta (periodicWeight N w) τ =
      ((3 : ℂ) ^ (1 / 2 : ℂ) / 6 * (-I * (σ : ℂ))) *
        transformedPeriodicKernel N w σ := by simpa only [hS2] using hbase
  change theta (periodicWeight N w) (ModularGroup.S • σM) = _
  rw [hnew, hper, hσM, hbase']
  rw [hσ]
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  field_simp
  ring

/-- The explicit lower-unipotent element of `SL(2, ℤ)` at the period `12N²`. -/
def lowerGamma : SL(2, ℤ) :=
  ModularGroup.S * ModularGroup.T ^ (12 * (N : ℤ) ^ 2) * ModularGroup.S⁻¹

omit [NeZero N] in
theorem lowerGamma_matrix : (lowerGamma N : Matrix (Fin 2) (Fin 2) ℤ) =
    !![1, 0; -(12 * (N : ℤ) ^ 2), 1] := by
  unfold lowerGamma
  rw [ModularGroup.S_inv, Matrix.SpecialLinearGroup.coe_mul,
    Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_neg,
    ModularGroup.coe_S, ModularGroup.coe_T_zpow]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_succ]

omit [NeZero N] in
/-- The verified lower-unipotent element lies in the principal congruence
subgroup of level `12N²`. -/
theorem lowerGamma_mem_Gamma : lowerGamma N ∈ CongruenceSubgroup.Gamma (12 * N ^ 2) := by
  have hT : ModularGroup.T ^ (12 * (N : ℤ) ^ 2) ∈
      CongruenceSubgroup.Gamma (12 * N ^ 2) := by
    simpa using CongruenceSubgroup.ModularGroup_T_pow_mem_Gamma
      (12 * (N : ℤ) ^ 2) (12 * (N : ℤ) ^ 2) (dvd_refl _)
  exact (CongruenceSubgroup.Gamma_normal (12 * N ^ 2)).conj_mem _ hT ModularGroup.S

omit [NeZero N] in
theorem lowerGamma_smul (τ : ℍ) :
    lowerGamma N • τ = ModularGroup.S •
      ((12 * (N : ℝ) ^ 2) +ᵥ (ModularGroup.S • τ)) := by
  unfold lowerGamma
  rw [mul_smul, mul_smul, ModularGroup.S_inv, ModularGroup.SL_neg_smul,
    UpperHalfPlane.modular_T_zpow_smul]
  push_cast
  rfl

omit [NeZero N] in
theorem lowerGamma_denom (τ : ℍ) :
    UpperHalfPlane.denom (lowerGamma N) τ = 1 - (12 * (N : ℂ) ^ 2) * τ := by
  rw [ModularGroup.denom_apply]
  rw [lowerGamma_matrix]
  simp
  ring

/-- The lower-unipotent `SL(2, ℤ)` action has exactly weight one. -/
theorem theta_periodicWeight_lowerGamma (w : ZMod N → ZMod N → ℂ) (τ : ℍ) :
    theta (periodicWeight N w) (lowerGamma N • τ) =
      (1 - (12 * (N : ℂ) ^ 2) * (τ : ℂ)) * theta (periodicWeight N w) τ := by
  rw [lowerGamma_smul]
  exact theta_periodicWeight_lowerUnipotent N w τ

/-- In slash notation the lower-unipotent congruence action fixes the
periodic weighted theta function. -/
theorem theta_periodicWeight_lowerGamma_slash (w : ZMod N → ZMod N → ℂ) :
    theta (periodicWeight N w) ∣[(1 : ℤ)] lowerGamma N = theta (periodicWeight N w) := by
  funext τ
  have hd : 1 - (12 * (N : ℂ) ^ 2) * (τ : ℂ) ≠ 0 := by
    rw [← lowerGamma_denom]
    exact UpperHalfPlane.denom_ne_zero (lowerGamma N) τ
  rw [ModularForm.SL_slash_apply, theta_periodicWeight_lowerGamma, lowerGamma_denom]
  simp only [zpow_neg, zpow_one]
  field_simp

end PeriodicWeights

section DiscriminantFibers

open EisensteinDiscriminantModule DiscriminantTheta

variable (M : ℕ) [NeZero M]

/-- The numerator lattice maps bijectively onto each Smith-coordinate fiber. -/
def smithFiberPoint (a b : ℤ) (u : ℤ × ℤ) : ℤ × ℤ :=
  (a, 2 * a + b) + latticeMul M u

theorem latticeMul_injective : Function.Injective (latticeMul M) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have hm : (smallModulus M : ℤ) ≠ 0 := by
    exact_mod_cast (NeZero.ne (smallModulus M))
  have h₁ := mul_left_cancel₀ hm (congrArg Prod.fst h)
  have h₂ := mul_left_cancel₀ hm (congrArg Prod.snd h)
  change a - 2 * b = c - 2 * d at h₁
  change 2 * a - b = 2 * c - d at h₂
  congr 1 <;> omega

theorem smithFiberPoint_injective (a b : ℤ) :
    Function.Injective (smithFiberPoint M a b) := by
  intro x y h
  apply latticeMul_injective M
  exact add_left_cancel h

omit [NeZero M] in
theorem smithFiberPoint_coordinates (a b : ℤ) (u : ℤ × ℤ) :
    smithCoordinates M (smithFiberPoint M a b u) = coordinatePoint M a b := by
  rw [smithFiberPoint, map_add, ← coordinatePoint_smith]
  have hk : latticeMul M u ∈ (smithCoordinates M).ker := by
    rw [← smithCoordinates_kernel]
    exact ⟨u, rfl⟩
  rw [AddMonoidHom.mem_ker.mp hk, add_zero]

omit [NeZero M] in
theorem smithFiberPoint_range (a b : ℤ) (z : ℤ × ℤ) :
    smithCoordinates M z = coordinatePoint M a b ↔
      z ∈ Set.range (smithFiberPoint M a b) := by
  constructor
  · intro hz
    have hk : z - (a, 2 * a + b) ∈ (smithCoordinates M).ker := by
      apply AddMonoidHom.mem_ker.mpr
      rw [map_sub, ← coordinatePoint_smith, hz, sub_self]
    rw [← smithCoordinates_kernel] at hk
    obtain ⟨u, hu⟩ := hk
    refine ⟨u, ?_⟩
    change (a, 2 * a + b) + latticeMul M u = z
    rw [hu]
    exact add_sub_cancel _ _
  · rintro ⟨u, rfl⟩
    exact smithFiberPoint_coordinates M a b u

/-- The chosen coordinates of a dual coset of the physical lattice. -/
def smithCosetFirst (a b : ℤ) : ℂ :=
  (3 * (a : ℂ) + 2 * (b : ℂ)) / (3 * (M : ℂ))

def smithCosetSecond (b : ℤ) : ℂ := (b : ℂ) / (3 * (M : ℂ))

omit [NeZero M] in
theorem smithCosetFirst_eq_dualShift (a b : ℤ) :
    smithCosetFirst M a b = ((dualShift M a b).1 : ℂ) := by
  simp [smithCosetFirst, dualShift]

omit [NeZero M] in
theorem smithCosetSecond_eq_dualShift (a b : ℤ) :
    smithCosetSecond M b = ((dualShift M a b).2 : ℂ) := by
  simp [smithCosetSecond, dualShift]

theorem thetaTerm_smithFiberPoint (a b : ℤ) (u : ℤ × ℤ) (τ : ℍ) :
    thetaTerm (smithFiberPoint M a b u) (scaleTau M τ) =
      cexp (2 * π * I *
        (((M : ℂ) * u.1 + smithCosetFirst M a b) ^ 2 -
          ((M : ℂ) * u.1 + smithCosetFirst M a b) *
            ((M : ℂ) * u.2 + smithCosetSecond M b) +
          ((M : ℂ) * u.2 + smithCosetSecond M b) ^ 2) * (τ : ℂ)) := by
  have hm : (M : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne M)
  unfold thetaTerm
  congr 1
  rcases u with ⟨u, v⟩
  have hf : smithFiberPoint M a b (u, v) =
      (a + (smallModulus M : ℤ) * (u - 2 * v),
        2 * a + b + (smallModulus M : ℤ) * (2 * u - v)) := rfl
  rw [hf]
  dsimp [smithCosetFirst, smithCosetSecond,
    scaleTau, binaryNorm, largeModulus, smallModulus]
  push_cast
  field_simp
  ring

/-- A coordinate vector is the genuine theta of its dual lattice coset;
the equality includes the factor `1/6` in `vectorTheta`. -/
theorem vectorTheta_coordinate (a b : ℤ) (τ : ℍ) :
    vectorTheta M (fun x => if x = coordinatePoint M a b then 1 else 0) τ =
      (6 : ℂ)⁻¹ * ThetaShiftedAnalytic.cosetTheta M
        (smithCosetFirst M a b) (smithCosetSecond M b) τ := by
  classical
  rw [ThetaShiftedAnalytic.cosetTheta_eq_tsum]
  unfold vectorTheta theta
  congr 1
  let f : ℤ × ℤ → ℂ := fun z =>
    (if smithCoordinates M z = coordinatePoint M a b then 1 else 0) *
      thetaTerm z (scaleTau M τ)
  have hs : Function.support f ⊆ Set.range (smithFiberPoint M a b) := by
    intro z hz
    by_contra h
    have hn : smithCoordinates M z ≠ coordinatePoint M a b := fun he =>
      h ((smithFiberPoint_range M a b z).mp he)
    exact hz (by simp [f, hn])
  calc
    ∑' z, f z = ∑' u, f (smithFiberPoint M a b u) :=
      ((smithFiberPoint_injective M a b).tsum_eq hs).symm
    _ = _ := by
      apply tsum_congr
      intro u
      simp only [f, smithFiberPoint_coordinates, if_pos, one_mul]
      exact thetaTerm_smithFiberPoint M a b u τ

/-- The two real slopes of a discriminant-pairing character in the original
Eisenstein coordinates. -/
def characterFirst (_a b : ℤ) : ℝ := -(b : ℝ) / (largeModulus M : ℝ)

def characterSecond (a b : ℤ) : ℝ :=
  (3 * (a : ℝ) + 2 * (b : ℝ)) / (largeModulus M : ℝ)

theorem character_weight_coordinates (a b : ℤ) (u : ℤ × ℤ) :
    bPhase M (coordinatePoint M a b) (smithCoordinates M u) =
      additiveWeight (characterFirst M a b) (characterSecond M a b) u := by
  rw [coordinatePoint_smith, bPhase_smith]
  unfold additiveWeight characterFirst characterSecond integralPairing
  congr 1
  push_cast
  ring

/-- The finite characters indexed by the literal perfect discriminant pairing
form a basis of all coefficient vectors. -/
noncomputable def characterBasis : Module.Basis (D M) ℂ (D M → ℂ) :=
  (AddChar.complexBasis (D M)).reindex (pairCharacterEquiv M).toEquiv.symm

theorem characterBasis_apply (d x : D M) : characterBasis M d x = bPhase M d x := by
  rw [characterBasis, Module.Basis.reindex_apply]
  simp [AddChar.complexBasis_apply, pairCharacterEquiv, pairCharacterHom, pairCharacter]

theorem characterBasis_expand (f : D M → ℂ) (x : D M) :
    f x = ∑ d : D M, (characterBasis M).repr f d * bPhase M d x := by
  have h := congrFun ((characterBasis M).sum_repr f) x
  simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, characterBasis_apply] using h.symm

theorem bPhase_neg_left (x y : D M) : bPhase M (-x) y = (bPhase M x y)⁻¹ := by
  have h : bPhase M (-x) y = bPhase M x (-y) := by
    change (pairCharacterHom M (-x)) y = (pairCharacterHom M x) (-y)
    rw [map_neg, AddChar.neg_apply]
  rw [h]
  exact AddChar.map_neg_eq_inv (pairCharacter M x) y

/-- Character orthogonality with the exact, unnormalized cardinality. -/
theorem sum_pairing_delta (x d : D M) :
    (∑ y : D M, (bPhase M x y)⁻¹ * bPhase M d y) =
      if x = d then (Fintype.card (D M) : ℂ) else 0 := by
  classical
  have hs : (∑ y : D M, (bPhase M x y)⁻¹ * bPhase M d y) =
      ∑ y : D M, pairCharacter M (d - x) y := by
    apply Finset.sum_congr rfl
    intro y hy
    rw [← bPhase_neg_left, ← bPhase_add_left]
    change bPhase M (-x + d) y = bPhase M (d - x) y
    congr 1
    abel
  rw [hs, AddChar.sum_eq_ite]
  have hz : pairCharacter M (d - x) = 0 ↔ x = d := by
    have h0 : pairCharacter M 0 = 0 := (pairCharacterHom M).map_zero
    rw [← h0, (pairCharacter_injective M).eq_iff, sub_eq_zero]
    exact eq_comm
  simp only [hz]

theorem scaleTau_S (τ : ℍ) :
    scaleTau M (ModularGroup.S • τ) =
      ModularGroup.S • ThetaShiftedAnalytic.tripleScaleUp M τ := by
  apply UpperHalfPlane.ext
  have hS (v : ℍ) : (↑(ModularGroup.S • v) : ℂ) = -(v : ℂ)⁻¹ := by
    rw [UpperHalfPlane.modular_S_smul]
    simp [inv_neg]
  change (↑(ModularGroup.S • τ) : ℂ) / (largeModulus M : ℂ) = _
  rw [hS, hS, ThetaShiftedAnalytic.coe_tripleScaleUp]
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne M)
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  simp only [largeModulus, smallModulus, Nat.cast_mul, Nat.cast_ofNat]
  field_simp

/-- A discriminant character transforms to the corresponding genuine dual
coset theta.  Eisenstein conjugation accounts for the coordinate convention. -/
theorem characterTheta_S_coset (a b : ℤ) (τ : ℍ) :
    theta (fun u => bPhase M (coordinatePoint M a b) (smithCoordinates M u))
      (scaleTau M (ModularGroup.S • τ)) =
      ((3 : ℂ) ^ (1 / 2 : ℂ) * (M : ℂ) ^ 2 * (-I * (τ : ℂ))) *
        ThetaShiftedAnalytic.cosetTheta M
          (smithCosetFirst M a b) (smithCosetSecond M b) τ := by
  let s : ℝ := characterFirst M a b
  let t : ℝ := characterSecond M a b
  have hweight :
      (fun u => bPhase M (coordinatePoint M a b) (smithCoordinates M u)) =
        additiveWeight s t := by
    funext u
    exact character_weight_coordinates M a b u
  have hkernel := ThetaShiftedAnalytic.dualKernel_eq_scaledCoset M (s : ℂ) (t : ℂ) τ
  change dualKernel s t (ThetaShiftedAnalytic.tripleScaleUp M τ) = _ at hkernel
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne M)
  have hfirst : (M : ℂ) * ((s : ℂ) + (t : ℂ)) =
      smithCosetFirst M a b - smithCosetSecond M b := by
    dsimp [s, t, characterFirst, characterSecond, smithCosetFirst, smithCosetSecond,
      largeModulus, smallModulus]
    push_cast
    field_simp
    ring
  have hsecond : (M : ℂ) * (s : ℂ) = -smithCosetSecond M b := by
    dsimp [s, characterFirst, smithCosetSecond, largeModulus, smallModulus]
    push_cast
    field_simp
  calc
    _ = ((3 : ℂ) ^ (1 / 2 : ℂ) / 6 *
        (-I * (ThetaShiftedAnalytic.tripleScaleUp M τ : ℂ))) *
          dualKernel s t (ThetaShiftedAnalytic.tripleScaleUp M τ) := by
      rw [scaleTau_S, hweight, theta_additiveWeight_weightOne_S]
      unfold dualKernel
      ring
    _ = ((3 : ℂ) ^ (1 / 2 : ℂ) * (M : ℂ) ^ 2 * (-I * (τ : ℂ))) *
        ThetaShiftedAnalytic.cosetTheta M
          ((M : ℂ) * ((s : ℂ) + t)) ((M : ℂ) * s) τ := by
      rw [hkernel, ThetaShiftedAnalytic.coe_tripleScaleUp]
      ring
    _ = _ := by
      rw [hfirst, hsecond, ThetaShiftedAnalytic.cosetTheta_conjugate]

theorem vectorTheta_character_S (a b : ℤ) (τ : ℍ) :
    vectorTheta M (fun x => bPhase M (coordinatePoint M a b) x)
      (ModularGroup.S • τ) =
      ((3 : ℂ) ^ (1 / 2 : ℂ) * (M : ℂ) ^ 2 * (-I * (τ : ℂ))) *
        vectorTheta M (fun x => if x = coordinatePoint M a b then 1 else 0) τ := by
  calc
    _ = (6 : ℂ)⁻¹ * theta
        (fun u => bPhase M (coordinatePoint M a b) (smithCoordinates M u))
        (scaleTau M (ModularGroup.S • τ)) := rfl
    _ = (6 : ℂ)⁻¹ * (((3 : ℂ) ^ (1 / 2 : ℂ) * (M : ℂ) ^ 2 * (-I * (τ : ℂ))) *
        ThetaShiftedAnalytic.cosetTheta M
          (smithCosetFirst M a b) (smithCosetSecond M b) τ) := by
      rw [characterTheta_S_coset]
    _ = _ := by rw [vectorTheta_coordinate]; ring

theorem vectorTheta_character_S_of_point (d : D M) (τ : ℍ) :
    vectorTheta M (fun x => bPhase M d x) (ModularGroup.S • τ) =
      ((3 : ℂ) ^ (1 / 2 : ℂ) * (M : ℂ) ^ 2 * (-I * (τ : ℂ))) *
        vectorTheta M (fun x => if x = d then 1 else 0) τ := by
  rcases d with ⟨a, b⟩
  obtain ⟨a', rfl⟩ := ZMod.intCast_surjective a
  obtain ⟨b', rfl⟩ := ZMod.intCast_surjective b
  exact vectorTheta_character_S M a' b' τ

/-- The negative-pairing Gauss transform is the cardinality times the
corresponding finite-character expansion coefficient. -/
theorem gauss_characterCoefficient (c : ℂ) (f : D M → ℂ) (x : D M) :
    ThetaCuspSymmetry.gaussTransform (fun x y => (bPhase M x y)⁻¹) c f x =
      (c * (Fintype.card (D M) : ℂ)) * (characterBasis M).repr f x := by
  classical
  unfold ThetaCuspSymmetry.gaussTransform
  calc
    _ = c * ∑ y : D M, (bPhase M x y)⁻¹ *
        ∑ d : D M, (characterBasis M).repr f d * bPhase M d y := by
      congr 1
      apply Finset.sum_congr rfl
      intro y hy
      rw [characterBasis_expand M f y]
    _ = c * ∑ d : D M, (characterBasis M).repr f d *
        (∑ y : D M, (bPhase M x y)⁻¹ * bPhase M d y) := by
      apply congrArg (c * ·)
      calc
        _ = ∑ y : D M, ∑ d : D M, (characterBasis M).repr f d *
            ((bPhase M x y)⁻¹ * bPhase M d y) := by
          apply Finset.sum_congr rfl
          intro y hy
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro d hd
          ring
        _ = _ := by rw [Finset.sum_comm]; simp only [Finset.mul_sum]
    _ = _ := by
      simp only [sum_pairing_delta, mul_ite, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, if_true]
      ring

/-- The convergent vector-theta lift preserves finite complex combinations. -/
theorem vectorTheta_sum {ι : Type*} [Fintype ι] (c : ι → ℂ)
    (f : ι → D M → ℂ) (τ : ℍ) :
    vectorTheta M (fun x => ∑ i, c i * f i x) τ =
      ∑ i, c i * vectorTheta M (f i) τ := by
  classical
  have hs (i : ι) : Summable (fun z : ℤ × ℤ =>
      c i * (f i (smithCoordinates M z) * thetaTerm z (scaleTau M τ))) := by
    have hb : ∀ z : ℤ × ℤ, ‖f i (smithCoordinates M z)‖ ≤ ∑ x : D M, ‖f i x‖ :=
      fun z => ThetaCuspSymmetry.finite_weight_bound (f i) _
    exact (summable_weighted_thetaTerm (fun z => f i (smithCoordinates M z))
      (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) hb (scaleTau M τ)).mul_left (c i)
  unfold vectorTheta theta
  calc
    _ = (6 : ℂ)⁻¹ * ∑' z : ℤ × ℤ, ∑ i, c i *
        (f i (smithCoordinates M z) * thetaTerm z (scaleTau M τ)) := by
      congr 1
      apply tsum_congr
      intro z
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i hi
      ring
    _ = (6 : ℂ)⁻¹ * ∑ i, ∑' z : ℤ × ℤ, c i *
        (f i (smithCoordinates M z) * thetaTerm z (scaleTau M τ)) := by
      rw [Summable.tsum_finsetSum (s := Finset.univ) (fun i _ => hs i)]
    _ = _ := by
      simp only [tsum_mul_left, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      ring

/-- The exact scalar in the weight-one S transform of the discriminant theta. -/
def thetaSScalar : ℂ :=
  (-I) * ((3 : ℂ) ^ (1 / 2 : ℂ)) / (3 * (M : ℂ) ^ 2)

theorem thetaSScalar_card :
    thetaSScalar M * (Fintype.card (D M) : ℂ) =
      (3 : ℂ) ^ (1 / 2 : ℂ) * (M : ℂ) ^ 2 * (-I) := by
  have hM : (M : ℂ) ≠ 0 := by exact_mod_cast (NeZero.ne M)
  rw [card_D]
  dsimp [thetaSScalar]
  push_cast
  field_simp

theorem gauss_characterExpansion (f : D M → ℂ) (x : D M) :
    ThetaCuspSymmetry.gaussTransform (fun x y => (bPhase M x y)⁻¹) (thetaSScalar M) f x =
      ∑ d : D M, ((thetaSScalar M * (Fintype.card (D M) : ℂ)) *
        (characterBasis M).repr f d) * (if x = d then 1 else 0) := by
  classical
  rw [gauss_characterCoefficient]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem vectorTheta_sum_character_S (f : D M → ℂ) (τ : ℍ) :
    vectorTheta M f (ModularGroup.S • τ) =
      ((3 : ℂ) ^ (1 / 2 : ℂ) * (M : ℂ) ^ 2 * (-I * (τ : ℂ))) *
        ∑ d : D M, (characterBasis M).repr f d *
          vectorTheta M (fun x => if x = d then 1 else 0) τ := by
  classical
  let coeff : D M → ℂ := fun d => (characterBasis M).repr f d
  have hf : f = fun x => ∑ d : D M, coeff d * bPhase M d x := by
    funext x
    exact characterBasis_expand M f x
  calc
    _ = ∑ d : D M, coeff d *
        vectorTheta M (fun x => bPhase M d x) (ModularGroup.S • τ) := by
      rw [hf, vectorTheta_sum]
    _ = _ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro d hd
      rw [vectorTheta_character_S_of_point]
      ring

theorem vectorTheta_gauss_expansion (f : D M → ℂ) (τ : ℍ) :
    vectorTheta M
        (ThetaCuspSymmetry.gaussTransform (fun x y => (bPhase M x y)⁻¹) (thetaSScalar M) f) τ =
      (thetaSScalar M * (Fintype.card (D M) : ℂ)) *
        ∑ d : D M, (characterBasis M).repr f d *
          vectorTheta M (fun x => if x = d then 1 else 0) τ := by
  classical
  have hg : ThetaCuspSymmetry.gaussTransform (fun x y => (bPhase M x y)⁻¹)
      (thetaSScalar M) f = fun x => ∑ d : D M,
        ((thetaSScalar M * (Fintype.card (D M) : ℂ)) * (characterBasis M).repr f d) *
          (if x = d then 1 else 0) := by
    funext x
    exact gauss_characterExpansion M f x
  rw [hg, vectorTheta_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro d hd
  ring

/-- The literal discriminant-vector theta obeys the weight-one S law with
the negative-pairing Gauss transform and its exact scalar. -/
theorem vectorTheta_S (f : D M → ℂ) :
    (vectorTheta M f ∣[(1 : ℤ)] ModularGroup.S) =
      vectorTheta M
        (ThetaCuspSymmetry.gaussTransform (fun x y => (bPhase M x y)⁻¹) (thetaSScalar M) f) := by
  funext τ
  rw [ModularForm.SL_slash_apply, ModularGroup.denom_S]
  simp only [Int.reduceNeg, zpow_neg, zpow_one]
  rw [vectorTheta_sum_character_S, vectorTheta_gauss_expansion, thetaSScalar_card]
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  field_simp

end DiscriminantFibers

end Langlands.ThetaModularTransform

end
