import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-!
# One alternating lift for a derivative and a reconstruction

The rows of H can be the coefficients of G, or the initial row followed by
the consecutive differences E. The two target directions are a and b.
No rank hypothesis on H is needed for the algebraic identities.
-/

open Matrix

namespace MarkedArea

variable {K I J : Type*} [CommRing K]

def area (p q : J → K) : Matrix J J K :=
  vecMulVec p q - vecMulVec q p

theorem shear (p q : J → K) (s : K) : area p (q + s • p) = area p q := by
  ext i j
  simp only [area, Matrix.sub_apply, vecMulVec_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  ring

variable [Fintype J]

theorem push (H : Matrix I J K) (p q : J → K) :
    H * area p q * Hᵀ = area (H *ᵥ p) (H *ᵥ q) := by
  simp only [area, Matrix.mul_sub, Matrix.sub_mul, mul_vecMulVec,
    vecMulVec_mul, vecMul_transpose]

theorem push_sheared (H : Matrix I J K) (p q : J → K) (a b : I → K) (s : K)
    (hp : H *ᵥ p = a) (hq : H *ᵥ q = b + s • a) :
    H * area p q * Hᵀ = area a b := by
  rw [push, hp, hq, shear]

/-- The column operators p gᵀ and q gᵀ project and transport the mark. -/
theorem decoder (p q g : J → K) (hp : g ⬝ᵥ p = 1) (hq : g ⬝ᵥ q = 0) :
    let D := vecMulVec p g
    let N := vecMulVec q g
    D * D = D ∧ N * D = N ∧ D * N = 0 ∧ N * N = 0 := by
  simp [vecMulVec_mul_vecMulVec, hp, hq]

variable [Fintype I]

/-- Even a lift that is not a decomposable exterior product gives a detector. -/
theorem contract (H : Matrix I J K) (B : Matrix J J K) (a b v : I → K)
    (h : H * B * Hᵀ = area a b) (ha : a ⬝ᵥ v = 0) (hb : b ⬝ᵥ v = 1) :
    H *ᵥ (B *ᵥ (Hᵀ *ᵥ v)) = a := by
  rw [mulVec_mulVec, mulVec_mulVec, h, area, Matrix.sub_mulVec,
    vecMulVec_mulVec, vecMulVec_mulVec, ha, hb]
  simp

/-- Dual contraction, used also when the second covector is not normalized. -/
theorem test (H : Matrix I J K) (B : Matrix J J K) (a b u v : I → K)
    (h : H * B * Hᵀ = area a b) (ha : a ⬝ᵥ v = 0) :
    (u ᵥ* H) ⬝ᵥ (B *ᵥ (Hᵀ *ᵥ v)) = (u ⬝ᵥ a) * (b ⬝ᵥ v) := by
  rw [← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, h,
    area, Matrix.sub_mulVec, vecMulVec_mulVec, vecMulVec_mulVec, ha]
  simp [dotProduct, Finset.sum_mul, mul_assoc]

/-- The full matrix sum counts each alternating entry twice. The dual
lower bound allows a completely arbitrary lift of the target. -/
theorem lower (H : Matrix I J ℝ) (B : Matrix J J ℝ) (a b u v : I → ℝ) (w : J → ℝ)
    (h : H * B * Hᵀ = area a b) (ha : a ⬝ᵥ v = 0)
    (hu : ∀ j, |(u ᵥ* H) j| ≤ w j) (hv : ∀ j, |(Hᵀ *ᵥ v) j| ≤ w j) :
    |(u ⬝ᵥ a) * (b ⬝ᵥ v)| ≤ ∑ i, ∑ j, w i * |B i j| * w j := by
  rw [← test H B a b u v h ha]
  change |∑ i, (u ᵥ* H) i * (∑ j, B i j * (Hᵀ *ᵥ v) j)| ≤ _
  simp only [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [abs_mul, abs_mul, ← mul_assoc]
  exact mul_le_mul (mul_le_mul_of_nonneg_right (hu i) (abs_nonneg _)) (hv j)
    (abs_nonneg _) (mul_nonneg ((abs_nonneg _).trans (hu i)) (abs_nonneg _))

omit [Fintype I] in
theorem upper (p q w : J → ℝ) (hw : ∀ j, 0 ≤ w j) :
    (∑ i, ∑ j, w i * |area p q i j| * w j) ≤
      2 * ((∑ i, w i * |p i|) * (∑ j, w j * |q j|)) := by
  calc
    _ ≤ ∑ i, ∑ j, ((w i * |p i|) * (w j * |q j|) +
          (w i * |q i|) * (w j * |p j|)) := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      simp only [area, Matrix.sub_apply, vecMulVec_apply]
      refine (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_sub _ _) (hw i)) (hw j)).trans ?_
      rw [abs_mul, abs_mul]
      exact le_of_eq (by ring)
    _ = _ := by
      simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
      ring

end MarkedArea
