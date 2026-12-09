import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Tactic

/-!
# Shifted Eisenstein theta inversion

This Mathlib-only analytic core proves absolute convergence and the explicit
weight-one S transform for the lattice sum of
`(m+a)² - (m+a)(n+b) + (n+b)²`, for arbitrary complex shifts `a,b`.
It uses parity to reduce the binary Gaussian to two one-dimensional Jacobi
theta products. The finite discriminant representation, congruence-kernel
invariance, and cusp behavior are separate obligations.
-/

noncomputable section
open Complex
open scoped Real UpperHalfPlane BigOperators
namespace Langlands.ThetaShiftedAnalytic

def binaryNorm (u : ℤ × ℤ) : ℤ := u.1 ^ 2 - u.1 * u.2 + u.2 ^ 2
def thetaTerm (u : ℤ × ℤ) (τ : ℂ) : ℂ :=
  cexp (2 * π * I * (binaryNorm u : ℂ) * τ)
def theta (w : ℤ × ℤ → ℂ) (τ : ℍ) : ℂ := ∑' u : ℤ × ℤ, w u * thetaTerm u τ

theorem norm_thetaTerm (u : ℤ × ℤ) (τ : ℂ) :
    ‖thetaTerm u τ‖ = Real.exp (-2 * π * (binaryNorm u : ℝ) * τ.im) := by
  simp [thetaTerm, Complex.norm_exp]

theorem sum_squares_le_twice_binaryNorm (u : ℤ × ℤ) :
    (u.1 : ℝ) ^ 2 + (u.2 : ℝ) ^ 2 ≤ 2 * (binaryNorm u : ℝ) := by
  dsimp [binaryNorm]
  push_cast
  nlinarith [sq_nonneg ((u.1 : ℝ) - u.2)]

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


def complexWeight (s t : ℂ) (u : ℤ × ℤ) : ℂ :=
  cexp (2 * π * I * (s * u.1 + t * u.2))

theorem norm_complexWeight (s t : ℂ) (u : ℤ × ℤ) :
    ‖complexWeight s t u‖ = Real.exp (-2 * π * (s.im * u.1 + t.im * u.2)) := by
  rw [complexWeight, Complex.norm_exp]
  congr 1
  simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
    Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.intCast_re,
    Complex.intCast_im]
  norm_num

theorem norm_complexWeighted_le (s t : ℂ) (τ : ℍ) (u : ℤ × ℤ) :
    ‖complexWeight s t u * thetaTerm u τ‖ ≤
      ‖jacobiTheta₂_term u.1 s τ‖ * ‖jacobiTheta₂_term u.2 t τ‖ := by
  rw [norm_mul, norm_complexWeight, norm_thetaTerm, norm_jacobiTheta₂_term,
    norm_jacobiTheta₂_term, ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp]
  simp only [UpperHalfPlane.coe_im]
  have h := mul_le_mul_of_nonneg_left (sum_squares_le_twice_binaryNorm u)
    (mul_nonneg Real.pi_pos.le τ.im_pos.le)
  nlinarith

theorem summable_complexWeighted (s t : ℂ) (τ : ℍ) :
    Summable (fun u : ℤ × ℤ => complexWeight s t u * thetaTerm u τ) := by
  have hs := ((summable_jacobiTheta₂_term_iff s τ).mpr τ.im_pos).norm
  have ht := ((summable_jacobiTheta₂_term_iff t τ).mpr τ.im_pos).norm
  exact (hs.mul_of_nonneg ht (fun _ => norm_nonneg _) (fun _ => norm_nonneg _)).of_norm_bounded
    (norm_complexWeighted_le s t τ)

private theorem even_termC (s t τ : ℂ) (k l : ℤ) :
    complexWeight s t (parityCoordinates (0, (k, l))) *
        thetaTerm (parityCoordinates (0, (k, l))) τ =
      jacobiTheta₂_term l s (2 * τ) * jacobiTheta₂_term k (s + 2 * t) (6 * τ) := by
  simp only [complexWeight, thetaTerm, binaryNorm, parityCoordinates, Equiv.coe_fn_mk,
    Fin.val_zero, Int.natCast_zero, add_zero, jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem odd_termC (s t τ : ℂ) (k l : ℤ) :
    complexWeight s t (parityCoordinates (1, (k, l))) *
        thetaTerm (parityCoordinates (1, (k, l))) τ =
      cexp (2 * π * I * (τ + s + t)) * jacobiTheta₂_term l (s + τ) (2 * τ) *
        jacobiTheta₂_term k (s + 2 * t + 3 * τ) (6 * τ) := by
  simp only [complexWeight, thetaTerm, binaryNorm, parityCoordinates, Equiv.coe_fn_mk,
    Fin.val_one, Int.natCast_one, jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem tsum_jacobi_productsC (z w τ σ : ℂ) (hτ : 0 < τ.im) (hσ : 0 < σ.im) :
    (∑' u : ℤ × ℤ, jacobiTheta₂_term u.2 z τ * jacobiTheta₂_term u.1 w σ) =
      jacobiTheta₂ z τ * jacobiTheta₂ w σ := by
  have hz := (summable_jacobiTheta₂_term_iff z τ).mpr hτ
  have hw := (summable_jacobiTheta₂_term_iff w σ).mpr hσ
  calc
    _ = ∑' u : ℤ × ℤ, jacobiTheta₂_term u.1 z τ * jacobiTheta₂_term u.2 w σ :=
      (Equiv.prodComm ℤ ℤ).tsum_eq _
    _ = _ := by
      simpa only [jacobiTheta₂] using (tsum_mul_tsum_of_summable_norm hz.norm hw.norm).symm

theorem theta_complexWeight_eq_jacobiProduct (s t : ℂ) (τ : ℍ) :
    theta (complexWeight s t) τ = jacobiProduct s t τ := by
  have h2 : 0 < (2 * (τ : ℂ)).im := by
    simpa using mul_pos (show (0 : ℝ) < 2 by norm_num) τ.im_pos
  have h6 : 0 < (6 * (τ : ℂ)).im := by
    simpa using mul_pos (show (0 : ℝ) < 6 by norm_num) τ.im_pos
  have hs := summable_complexWeighted s t τ
  have hp : Summable (fun u : Fin 2 × (ℤ × ℤ) =>
      complexWeight s t (parityCoordinates u) * thetaTerm (parityCoordinates u) τ) :=
    hs.comp_injective parityCoordinates.injective
  have heven : (∑' u : ℤ × ℤ, complexWeight s t (parityCoordinates (0, u)) *
      thetaTerm (parityCoordinates (0, u)) τ) =
      jacobiTheta₂ s (2 * τ) * jacobiTheta₂ (s + 2 * t) (6 * τ) := by
    calc
      _ = ∑' u : ℤ × ℤ, jacobiTheta₂_term u.2 s (2 * τ) *
          jacobiTheta₂_term u.1 (s + 2 * t) (6 * τ) :=
        tsum_congr (fun u => even_termC s t τ u.1 u.2)
      _ = _ := tsum_jacobi_productsC _ _ _ _ h2 h6
  have hodd : (∑' u : ℤ × ℤ, complexWeight s t (parityCoordinates (1, u)) *
      thetaTerm (parityCoordinates (1, u)) τ) =
      cexp (2 * π * I * ((τ : ℂ) + s + t)) * jacobiTheta₂ (s + τ) (2 * τ) *
        jacobiTheta₂ (s + 2 * t + 3 * τ) (6 * τ) := by
    calc
      _ = ∑' u : ℤ × ℤ, cexp (2 * π * I * ((τ : ℂ) + s + t)) *
          (jacobiTheta₂_term u.2 (s + τ) (2 * τ) *
            jacobiTheta₂_term u.1 (s + 2 * t + 3 * τ) (6 * τ)) := by
          apply tsum_congr
          intro u
          rw [odd_termC s t τ u.1 u.2]
          ring
      _ = cexp (2 * π * I * ((τ : ℂ) + s + t)) *
          (∑' u : ℤ × ℤ, jacobiTheta₂_term u.2 (s + τ) (2 * τ) *
            jacobiTheta₂_term u.1 (s + 2 * t + 3 * τ) (6 * τ)) := tsum_mul_left
      _ = _ := by rw [tsum_jacobi_productsC _ _ _ _ h2 h6]; ring
  calc
    theta (complexWeight s t) τ = ∑' u : Fin 2 × (ℤ × ℤ),
        complexWeight s t (parityCoordinates u) * thetaTerm (parityCoordinates u) τ :=
      (parityCoordinates.tsum_eq _).symm
    _ = ∑ i : Fin 2, ∑' u : ℤ × ℤ,
        complexWeight s t (parityCoordinates (i, u)) * thetaTerm (parityCoordinates (i, u)) τ := by
      rw [hp.tsum_prod, tsum_fintype]
    _ = _ := by rw [Fin.sum_univ_two, heven, hodd]; rfl

theorem theta_complexWeight_S (s t : ℂ) (τ : ℍ) :
    theta (complexWeight s t) (ModularGroup.S • τ) =
      ((3 : ℂ) ^ (1 / 2 : ℂ) / 6 * (-I * (τ : ℂ))) *
        cexp (π * I * (τ : ℂ) * (s ^ 2 / 2 + (s + 2 * t) ^ 2 / 6)) *
          dualJacobiProduct s t τ := by
  rw [theta_complexWeight_eq_jacobiProduct, UpperHalfPlane.modular_S_smul,
    ← squareRootFactor τ τ.ne_zero]
  simpa only [inv_neg, neg_div, one_div] using jacobiProduct_S s t τ τ.ne_zero


def shiftedTheta (a b : ℂ) (τ : ℍ) : ℂ :=
  ∑' u : ℤ × ℤ, cexp (2 * π * I *
    (((u.1 : ℂ) + a) ^ 2 - ((u.1 : ℂ) + a) * ((u.2 : ℂ) + b) +
      ((u.2 : ℂ) + b) ^ 2) * (τ : ℂ))

theorem shiftedExponent (a b : ℂ) (u : ℤ × ℤ) :
    ((u.1 : ℂ) + a) ^ 2 - ((u.1 : ℂ) + a) * ((u.2 : ℂ) + b) +
      ((u.2 : ℂ) + b) ^ 2 =
    (binaryNorm u : ℂ) + ((2 * a - b) * u.1 + (2 * b - a) * u.2) +
      (a ^ 2 - a * b + b ^ 2) := by
  simp only [binaryNorm]
  push_cast
  ring

theorem shiftedTerm_factor (a b τ : ℂ) (u : ℤ × ℤ) :
    cexp (2 * π * I *
      (((u.1 : ℂ) + a) ^ 2 - ((u.1 : ℂ) + a) * ((u.2 : ℂ) + b) +
        ((u.2 : ℂ) + b) ^ 2) * τ) =
    cexp (2 * π * I * τ * (a ^ 2 - a * b + b ^ 2)) *
      (complexWeight (τ * (2 * a - b)) (τ * (2 * b - a)) u * thetaTerm u τ) := by
  rw [shiftedExponent]
  simp only [complexWeight, thetaTerm, ← Complex.exp_add]
  congr 1
  ring

theorem shiftedTheta_eq (a b : ℂ) (τ : ℍ) :
    shiftedTheta a b τ = cexp (2 * π * I * (τ : ℂ) * (a ^ 2 - a * b + b ^ 2)) *
      theta (complexWeight ((τ : ℂ) * (2 * a - b)) ((τ : ℂ) * (2 * b - a))) τ := by
  unfold shiftedTheta theta
  rw [← tsum_mul_left]
  exact tsum_congr (shiftedTerm_factor a b τ)

theorem summable_shiftedTheta (a b : ℂ) (τ : ℍ) :
    Summable (fun u : ℤ × ℤ => cexp (2 * π * I *
      (((u.1 : ℂ) + a) ^ 2 - ((u.1 : ℂ) + a) * ((u.2 : ℂ) + b) +
        ((u.2 : ℂ) + b) ^ 2) * (τ : ℂ))) := by
  apply ((summable_complexWeighted ((τ : ℂ) * (2 * a - b))
    ((τ : ℂ) * (2 * b - a)) τ).mul_left
      (cexp (2 * π * I * (τ : ℂ) * (a ^ 2 - a * b + b ^ 2)))).congr
  intro u
  exact (shiftedTerm_factor a b τ u).symm


theorem gaussianDualCancellation (z c A B Q : ℂ) (hzc : z * c = -1)
    (hq : A ^ 2 / 2 + (A + 2 * B) ^ 2 / 6 = 2 * Q) :
    cexp (2 * π * I * c * Q) *
      cexp (π * I * z * ((c * A) ^ 2 / 2 + (c * A + 2 * (c * B)) ^ 2 / 6)) = 1 := by
  have hzcc : z * c ^ 2 = -c := by
    calc
      _ = c * (z * c) := by ring
      _ = -c := by rw [hzc]; ring
  have hfact : (c * A) ^ 2 / 2 + (c * A + 2 * (c * B)) ^ 2 / 6 =
      c ^ 2 * (A ^ 2 / 2 + (A + 2 * B) ^ 2 / 6) := by ring
  have hphase : 2 * π * I * c * Q +
      π * I * z * ((c * A) ^ 2 / 2 + (c * A + 2 * (c * B)) ^ 2 / 6) = 0 := by
    rw [hfact, hq]
    rw [show π * I * z * (c ^ 2 * (2 * Q)) = π * I * (z * c ^ 2) * (2 * Q) by ring, hzcc]
    ring
  rw [← Complex.exp_add, hphase, Complex.exp_zero]

/-- The S-transform of every translated Eisenstein lattice theta, with both
dual-lattice parity components displayed. -/
theorem shiftedTheta_S (a b : ℂ) (τ : ℍ) :
    shiftedTheta a b (ModularGroup.S • τ) =
      ((3 : ℂ) ^ (1 / 2 : ℂ) / 6 * (-I * (τ : ℂ))) *
        (jacobiTheta₂ (-a + b / 2) ((τ : ℂ) / 2) *
            jacobiTheta₂ (-b / 2) ((τ : ℂ) / 6) +
         jacobiTheta₂ (-a + b / 2 - 1 / 2) ((τ : ℂ) / 2) *
            jacobiTheta₂ (-b / 2 - 1 / 2) ((τ : ℂ) / 6)) := by
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  let c : ℂ := -1 / (τ : ℂ)
  let A : ℂ := 2 * a - b
  let B : ℂ := 2 * b - a
  let Q : ℂ := a ^ 2 - a * b + b ^ 2
  have hσ : (↑(ModularGroup.S • τ) : ℂ) = c := by
    rw [UpperHalfPlane.modular_S_smul]
    change (-(τ : ℂ))⁻¹ = -1 / (τ : ℂ)
    rw [inv_neg]
    ring
  rw [shiftedTheta_eq, theta_complexWeight_S, hσ]
  change cexp (2 * π * I * c * Q) *
    (((3 : ℂ) ^ (1 / 2 : ℂ) / 6 * (-I * (τ : ℂ))) *
      cexp (π * I * (τ : ℂ) * ((c * A) ^ 2 / 2 + (c * A + 2 * (c * B)) ^ 2 / 6)) *
        dualJacobiProduct (c * A) (c * B) τ) = _
  have hzc : (τ : ℂ) * c = -1 := by dsimp [c]; field_simp
  have harg1 : (τ : ℂ) * (c * A) / 2 = -a + b / 2 := by
    dsimp [A]
    rw [← mul_assoc, hzc]
    ring
  have harg2 : (τ : ℂ) * (c * A + 2 * (c * B)) / 6 = -b / 2 := by
    rw [show c * A + 2 * (c * B) = c * (A + 2 * B) by ring, ← mul_assoc, hzc]
    dsimp [A, B]
    ring
  have hq : A ^ 2 / 2 + (A + 2 * B) ^ 2 / 6 = 2 * Q := by dsimp [A, B, Q]; ring
  have he : cexp (2 * π * I * c * Q) *
      cexp (π * I * (τ : ℂ) * ((c * A) ^ 2 / 2 + (c * A + 2 * (c * B)) ^ 2 / 6)) = 1 := by
    exact gaussianDualCancellation τ c A B Q hzc hq
  unfold dualJacobiProduct
  rw [harg1, harg2]
  have reorder (A B C D : ℂ) : A * (B * C * D) = B * (A * C) * D := by ring
  rw [reorder, he, mul_one]

section ScaledCosets

variable (M : ℕ) [NeZero M]

private theorem Mpos : (0 : ℝ) < M := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne M)

def scaleUp (τ : ℍ) : ℍ :=
  (⟨(M : ℝ) ^ 2, pow_pos (Mpos M) 2⟩ : {r : ℝ // 0 < r}) • τ

def scaleDown (τ : ℍ) : ℍ :=
  (⟨((M : ℝ) ^ 2)⁻¹, inv_pos.mpr (pow_pos (Mpos M) 2)⟩ : {r : ℝ // 0 < r}) • τ

theorem coe_scaleUp (τ : ℍ) : (scaleUp M τ : ℂ) = (M : ℂ) ^ 2 * τ := by
  rw [scaleUp, UpperHalfPlane.coe_pos_real_smul]
  change ((M : ℝ) ^ 2) • (τ : ℂ) = _
  rw [Complex.real_smul]
  push_cast
  rfl

theorem coe_scaleDown (τ : ℍ) : (scaleDown M τ : ℂ) = (τ : ℂ) / (M : ℂ) ^ 2 := by
  rw [scaleDown, UpperHalfPlane.coe_pos_real_smul]
  change (((M : ℝ) ^ 2)⁻¹) • (τ : ℂ) = _
  rw [Complex.real_smul]
  push_cast
  ring

theorem scaleUp_S (τ : ℍ) :
    scaleUp M (ModularGroup.S • τ) = ModularGroup.S • scaleDown M τ := by
  apply UpperHalfPlane.ext
  have hS (v : ℍ) : (↑(ModularGroup.S • v) : ℂ) = -(v : ℂ)⁻¹ := by
    rw [UpperHalfPlane.modular_S_smul]
    simp [inv_neg]
  rw [coe_scaleUp, hS, hS, coe_scaleDown]
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
  field_simp

/-- Actual theta of a translate of the scaled Eisenstein lattice. -/
def cosetTheta (a b : ℂ) (τ : ℍ) : ℂ :=
  shiftedTheta (a / M) (b / M) (scaleUp M τ)

private theorem scaledNorm_identity (m x y a b : ℂ) (hm : m ≠ 0) :
    ((x + a / m) ^ 2 - (x + a / m) * (y + b / m) + (y + b / m) ^ 2) * m ^ 2 =
      (m * x + a) ^ 2 - (m * x + a) * (m * y + b) + (m * y + b) ^ 2 := by
  field_simp

theorem cosetTheta_eq_tsum (a b : ℂ) (τ : ℍ) :
    cosetTheta M a b τ = ∑' u : ℤ × ℤ, cexp (2 * π * I *
      (((M : ℂ) * u.1 + a) ^ 2 - ((M : ℂ) * u.1 + a) * ((M : ℂ) * u.2 + b) +
        ((M : ℂ) * u.2 + b) ^ 2) * (τ : ℂ)) := by
  unfold cosetTheta shiftedTheta
  apply tsum_congr
  intro u
  rw [coe_scaleUp]
  congr 1
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  rw [show 2 * π * I * (((u.1 : ℂ) + a / M) ^ 2 -
      ((u.1 : ℂ) + a / M) * ((u.2 : ℂ) + b / M) + ((u.2 : ℂ) + b / M) ^ 2) *
        ((M : ℂ) ^ 2 * (τ : ℂ)) =
      2 * π * I * ((((u.1 : ℂ) + a / M) ^ 2 -
      ((u.1 : ℂ) + a / M) * ((u.2 : ℂ) + b / M) + ((u.2 : ℂ) + b / M) ^ 2) *
        (M : ℂ) ^ 2) * (τ : ℂ) by ring, scaledNorm_identity _ _ _ _ _ hM]

/-- Translating a representative by the scaled lattice leaves its theta
series unchanged. -/
theorem cosetTheta_add_lattice (a b : ℂ) (r s : ℤ) (τ : ℍ) :
    cosetTheta M (a + (M : ℂ) * r) (b + (M : ℂ) * s) τ = cosetTheta M a b τ := by
  rw [cosetTheta_eq_tsum, cosetTheta_eq_tsum]
  let f : ℤ × ℤ → ℂ := fun u => cexp (2 * π * I *
    (((M : ℂ) * u.1 + a) ^ 2 - ((M : ℂ) * u.1 + a) * ((M : ℂ) * u.2 + b) +
      ((M : ℂ) * u.2 + b) ^ 2) * (τ : ℂ))
  calc
    _ = ∑' u : ℤ × ℤ, f (u + (r, s)) := by
      apply tsum_congr
      intro u
      dsimp [f]
      congr 1
      push_cast
      ring
    _ = _ := (Equiv.addRight (r, s)).tsum_eq f

private def conjugationOnCoords : (ℤ × ℤ) ≃ (ℤ × ℤ) where
  toFun u := (u.1 - u.2, -u.2)
  invFun u := (u.1 - u.2, -u.2)
  left_inv := by rintro ⟨x, y⟩; apply Prod.ext <;> simp
  right_inv := by rintro ⟨x, y⟩; apply Prod.ext <;> simp

/-- Complex conjugation of the Eisenstein lattice preserves its coset theta. -/
theorem cosetTheta_conjugate (a b : ℂ) (τ : ℍ) :
    cosetTheta M (a - b) (-b) τ = cosetTheta M a b τ := by
  rw [cosetTheta_eq_tsum, cosetTheta_eq_tsum]
  let f : ℤ × ℤ → ℂ := fun u => cexp (2 * π * I *
    (((M : ℂ) * u.1 + a) ^ 2 - ((M : ℂ) * u.1 + a) * ((M : ℂ) * u.2 + b) +
      ((M : ℂ) * u.2 + b) ^ 2) * (τ : ℂ))
  calc
    _ = ∑' u : ℤ × ℤ, f (conjugationOnCoords u) := by
      apply tsum_congr
      intro u
      dsimp [f, conjugationOnCoords]
      congr 1
      push_cast
      ring
    _ = _ := conjugationOnCoords.tsum_eq f

theorem cosetTheta_S (a b : ℂ) (τ : ℍ) :
    cosetTheta M a b (ModularGroup.S • τ) =
      ((3 : ℂ) ^ (1 / 2 : ℂ) / 6 * (-I * (scaleDown M τ : ℂ))) *
        (jacobiTheta₂ (-a / M + (b / M) / 2) ((scaleDown M τ : ℂ) / 2) *
            jacobiTheta₂ (-(b / M) / 2) ((scaleDown M τ : ℂ) / 6) +
         jacobiTheta₂ (-a / M + (b / M) / 2 - 1 / 2) ((scaleDown M τ : ℂ) / 2) *
            jacobiTheta₂ (-(b / M) / 2 - 1 / 2) ((scaleDown M τ : ℂ) / 6)) := by
  unfold cosetTheta
  rw [scaleUp_S]
  simpa only [neg_div] using shiftedTheta_S (a / M) (b / M) (scaleDown M τ)

end ScaledCosets

section JacobiParity

def parityIntegers : Fin 2 × ℤ ≃ ℤ where
  toFun u := 2 * u.2 + u.1.val
  invFun n := if n % 2 = 0 then (0, n / 2) else (1, n / 2)
  left_inv := by
    rintro ⟨i, k⟩
    fin_cases i
    · simp
    · simp
      omega
  right_inv := by
    intro n
    dsimp
    split_ifs <;> simp <;> omega

private theorem parity_even_term (z τ : ℂ) (k : ℤ) :
    jacobiTheta₂_term (2 * k) z τ = jacobiTheta₂_term k (2 * z) (4 * τ) := by
  simp only [jacobiTheta₂_term]
  congr 1
  push_cast
  ring

private theorem parity_odd_term (z τ : ℂ) (k : ℤ) :
    jacobiTheta₂_term (2 * k + 1) z τ = cexp (π * I * τ + 2 * π * I * z) *
      jacobiTheta₂_term k (2 * z + 2 * τ) (4 * τ) := by
  simp only [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  push_cast
  ring

private theorem half_term (z τ : ℂ) (n : ℤ) :
    jacobiTheta₂_term n (z - 1 / 2) τ =
      cexp (-π * I * (n : ℂ)) * jacobiTheta₂_term n z τ := by
  simp only [jacobiTheta₂_term, ← Complex.exp_add]
  congr 1
  ring

private theorem exp_half_even (k : ℤ) : cexp (-π * I * (2 * (k : ℂ))) = 1 := by
  have he : -π * I * (2 * (k : ℂ)) = ((-k : ℤ) : ℂ) * (2 * π * I) := by
    push_cast
    ring
  rw [he, Complex.exp_int_mul_two_pi_mul_I]

private theorem exp_half_odd (k : ℤ) : cexp (-π * I * (2 * (k : ℂ) + 1)) = -1 := by
  have he : -π * I * (2 * (k : ℂ) + 1) =
      ((-k : ℤ) : ℂ) * (2 * π * I) + (-π * I) := by push_cast; ring
  rw [he, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, one_mul,
    show (-π : ℂ) * I = -(π * I) by ring, Complex.exp_neg, Complex.exp_pi_mul_I]
  norm_num

private theorem jacobi_sum_parity (z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiTheta₂ z τ =
      (∑' k : ℤ, jacobiTheta₂_term (2 * k) z τ) +
        ∑' k : ℤ, jacobiTheta₂_term (2 * k + 1) z τ := by
  have hs := (summable_jacobiTheta₂_term_iff z τ).mpr hτ
  have hp : Summable (fun u : Fin 2 × ℤ => jacobiTheta₂_term (parityIntegers u) z τ) :=
    hs.comp_injective parityIntegers.injective
  calc
    jacobiTheta₂ z τ = ∑' u : Fin 2 × ℤ, jacobiTheta₂_term (parityIntegers u) z τ :=
      (parityIntegers.tsum_eq _).symm
    _ = ∑ i : Fin 2, ∑' k : ℤ, jacobiTheta₂_term (parityIntegers (i, k)) z τ := by
      rw [hp.tsum_prod, tsum_fintype]
    _ = _ := by rw [Fin.sum_univ_two]; simp [parityIntegers]

theorem jacobi_even_odd (z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiTheta₂ z τ = jacobiTheta₂ (2 * z) (4 * τ) +
      cexp (π * I * τ + 2 * π * I * z) * jacobiTheta₂ (2 * z + 2 * τ) (4 * τ) := by
  rw [jacobi_sum_parity z τ hτ]
  simp_rw [parity_even_term, parity_odd_term, tsum_mul_left]
  rfl

theorem jacobi_half_even_odd (z τ : ℂ) (hτ : 0 < τ.im) :
    jacobiTheta₂ (z - 1 / 2) τ = jacobiTheta₂ (2 * z) (4 * τ) -
      cexp (π * I * τ + 2 * π * I * z) * jacobiTheta₂ (2 * z + 2 * τ) (4 * τ) := by
  rw [jacobi_sum_parity (z - 1 / 2) τ hτ]
  have he (k : ℤ) : jacobiTheta₂_term (2 * k) (z - 1 / 2) τ =
      jacobiTheta₂_term k (2 * z) (4 * τ) := by
    rw [half_term, show ((2 * k : ℤ) : ℂ) = 2 * (k : ℂ) by push_cast; ring,
      exp_half_even, one_mul, parity_even_term]
  have ho (k : ℤ) : jacobiTheta₂_term (2 * k + 1) (z - 1 / 2) τ =
      -(cexp (π * I * τ + 2 * π * I * z) *
        jacobiTheta₂_term k (2 * z + 2 * τ) (4 * τ)) := by
    rw [half_term, show ((2 * k + 1 : ℤ) : ℂ) = 2 * (k : ℂ) + 1 by push_cast; ring,
      exp_half_odd, neg_one_mul, parity_odd_term]
  simp_rw [he, ho, tsum_neg, tsum_mul_left]
  simp [jacobiTheta₂, sub_eq_add_neg]

/-- The two dual parity components are twice an ordinary Eisenstein theta. -/
theorem dualJacobi_eq_twice_theta (z1 z2 : ℂ) (τ : ℍ) :
    jacobiTheta₂ z1 (3 * (τ : ℂ) / 2) * jacobiTheta₂ z2 ((τ : ℂ) / 2) +
      jacobiTheta₂ (z1 - 1 / 2) (3 * (τ : ℂ) / 2) *
        jacobiTheta₂ (z2 - 1 / 2) ((τ : ℂ) / 2) =
    2 * theta (complexWeight (2 * z2) (z1 - z2)) τ := by
  have h1 : 0 < (3 * (τ : ℂ) / 2).im := by
    simpa using mul_pos (show (0 : ℝ) < 3 / 2 by norm_num) τ.im_pos
  have h2 : 0 < ((τ : ℂ) / 2).im := by
    simpa using div_pos τ.im_pos (show (0 : ℝ) < 2 by norm_num)
  rw [theta_complexWeight_eq_jacobiProduct]
  unfold jacobiProduct
  rw [jacobi_even_odd z1 (3 * (τ : ℂ) / 2) h1,
    jacobi_even_odd z2 ((τ : ℂ) / 2) h2,
    jacobi_half_even_odd z1 (3 * (τ : ℂ) / 2) h1,
    jacobi_half_even_odd z2 ((τ : ℂ) / 2) h2]
  have hs1 : 4 * (3 * (τ : ℂ) / 2) = 6 * τ := by ring
  have hs2 : 4 * ((τ : ℂ) / 2) = 2 * τ := by ring
  have hs3 : 2 * z1 + 2 * (3 * (τ : ℂ) / 2) = 2 * z1 + 3 * τ := by ring
  have hs4 : 2 * z2 + 2 * ((τ : ℂ) / 2) = 2 * z2 + τ := by ring
  have hs5 : 2 * z2 + 2 * (z1 - z2) = 2 * z1 := by ring
  have hs6 : 2 * z2 + 2 * (z1 - z2) + 3 * τ = 2 * z1 + 3 * τ := by ring
  have hs7 : (τ : ℂ) + 2 * z2 + (z1 - z2) = τ + z1 + z2 := by ring
  have he : cexp (π * I * (3 * (τ : ℂ) / 2) + 2 * π * I * z1) *
      cexp (π * I * ((τ : ℂ) / 2) + 2 * π * I * z2) =
      cexp (2 * π * I * ((τ : ℂ) + z1 + z2)) := by
    rw [← Complex.exp_add]
    congr 1
    ring
  rw [hs1, hs2, hs3, hs4, hs6, hs5, hs7, ← he]
  ring

end JacobiParity

/-- Division of an upper-half-plane point by three. -/
def scaleThird (τ : ℍ) : ℍ :=
  (⟨(1 / 3 : ℝ), by norm_num⟩ : {r : ℝ // 0 < r}) • τ

theorem coe_scaleThird (τ : ℍ) : (scaleThird τ : ℂ) = (τ : ℂ) / 3 := by
  rw [scaleThird, UpperHalfPlane.coe_pos_real_smul]
  change (1 / 3 : ℝ) • (τ : ℂ) = _
  rw [Complex.real_smul]
  push_cast
  ring

/-- The two Jacobi factors in the S law combine into the theta series of a
single explicitly shifted Eisenstein lattice. -/
theorem dualKernel_eq_shiftedTheta (s t : ℂ) (τ : ℍ) :
    cexp (π * I * (τ : ℂ) * (s ^ 2 / 2 + (s + 2 * t) ^ 2 / 6)) *
        dualJacobiProduct s t τ = 2 * shiftedTheta (s + t) s (scaleThird τ) := by
  let z1 : ℂ := (τ : ℂ) * s / 2
  let z2 : ℂ := (τ : ℂ) * (s + 2 * t) / 6
  have hj := dualJacobi_eq_twice_theta z1 z2 (scaleThird τ)
  have h1 : 3 * (scaleThird τ : ℂ) / 2 = (τ : ℂ) / 2 := by rw [coe_scaleThird]; ring
  have h2 : (scaleThird τ : ℂ) / 2 = (τ : ℂ) / 6 := by rw [coe_scaleThird]; ring
  have hz1 : 2 * z2 = (τ : ℂ) * (s + 2 * t) / 3 := by dsimp [z2]; ring
  have hz2 : z1 - z2 = (τ : ℂ) * (s - t) / 3 := by dsimp [z1, z2]; ring
  rw [h1, h2, hz1, hz2] at hj
  have hj' : dualJacobiProduct s t τ =
      2 * theta (complexWeight ((τ : ℂ) * (s + 2 * t) / 3)
        ((τ : ℂ) * (s - t) / 3)) (scaleThird τ) := by
    simpa only [dualJacobiProduct, z1, z2] using hj
  have hs := shiftedTheta_eq (s + t) s (scaleThird τ)
  rw [coe_scaleThird] at hs
  have ha : (τ : ℂ) / 3 * (2 * (s + t) - s) = (τ : ℂ) * (s + 2 * t) / 3 := by ring
  have hb : (τ : ℂ) / 3 * (2 * s - (s + t)) = (τ : ℂ) * (s - t) / 3 := by ring
  have he : 2 * π * I * ((τ : ℂ) / 3) * ((s + t) ^ 2 - (s + t) * s + s ^ 2) =
      π * I * (τ : ℂ) * (s ^ 2 / 2 + (s + 2 * t) ^ 2 / 6) := by ring
  rw [ha, hb, he] at hs
  rw [hj', hs]
  ring

section ScaledDualKernel

variable (M : ℕ) [NeZero M]

/-- Scaling by `3M²`, the inverse scale in the discriminant model. -/
def tripleScaleUp (τ : ℍ) : ℍ :=
  (⟨3 * (M : ℝ) ^ 2, by have hM := Mpos M; positivity⟩ : {r : ℝ // 0 < r}) • τ

theorem coe_tripleScaleUp (τ : ℍ) :
    (tripleScaleUp M τ : ℂ) = 3 * (M : ℂ) ^ 2 * τ := by
  rw [tripleScaleUp, UpperHalfPlane.coe_pos_real_smul]
  change (3 * (M : ℝ) ^ 2) • (τ : ℂ) = _
  rw [Complex.real_smul]
  push_cast
  rfl

theorem scaleThird_tripleScaleUp (τ : ℍ) :
    scaleThird (tripleScaleUp M τ) = scaleUp M τ := by
  apply UpperHalfPlane.ext
  rw [coe_scaleThird, coe_tripleScaleUp, coe_scaleUp]
  ring

/-- At the discriminant scale, a Fourier kernel is twice the theta series of
the displayed coset of `M ℤ²`. -/
theorem dualKernel_eq_scaledCoset (s t : ℂ) (τ : ℍ) :
    cexp (π * I * (tripleScaleUp M τ : ℂ) * (s ^ 2 / 2 + (s + 2 * t) ^ 2 / 6)) *
        dualJacobiProduct s t (tripleScaleUp M τ) =
      2 * cosetTheta M ((M : ℂ) * (s + t)) ((M : ℂ) * s) τ := by
  rw [dualKernel_eq_shiftedTheta, scaleThird_tripleScaleUp]
  unfold cosetTheta
  have hM : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne M)
  have h1 : (M : ℂ) * (s + t) / M = s + t := by field_simp
  have h2 : (M : ℂ) * s / M = s := by field_simp
  rw [h1, h2]

end ScaledDualKernel

end Langlands.ThetaShiftedAnalytic
