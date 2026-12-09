import Mathlib

/-! Explicit Heisenberg groups and the polarization subgroup used in Paper 17.
These are concrete finite groups, not postulated Galois realizations. -/

namespace DleenMath.WeightedDivisionFlags

open scoped BigOperators

def dot3 {r : ℕ} (x y : Fin r → ZMod 3) : ZMod 3 := ∑ i, x i * y i

theorem dot3_add_left {r : ℕ} (x y z : Fin r → ZMod 3) :
    dot3 (x + y) z = dot3 x z + dot3 y z := by
  simp [dot3, add_mul, Finset.sum_add_distrib]

theorem dot3_add_right {r : ℕ} (x y z : Fin r → ZMod 3) :
    dot3 x (y + z) = dot3 x y + dot3 x z := by
  simp [dot3, mul_add, Finset.sum_add_distrib]

@[simp] theorem dot3_neg_left {r : ℕ} (x y : Fin r → ZMod 3) :
    dot3 (-x) y = -dot3 x y := by simp [dot3]

@[simp] theorem dot3_neg_right {r : ℕ} (x y : Fin r → ZMod 3) :
    dot3 x (-y) = -dot3 x y := by simp [dot3]

@[simp] theorem dot3_zero_left {r : ℕ} (y : Fin r → ZMod 3) : dot3 0 y = 0 := by
  simp [dot3]

@[simp] theorem dot3_zero_right {r : ℕ} (x : Fin r → ZMod 3) : dot3 x 0 = 0 := by
  simp [dot3]

@[ext] structure Heisenberg (r : ℕ) where
  x : Fin r → ZMod 3
  y : Fin r → ZMod 3
  z : ZMod 3
  deriving DecidableEq, Fintype

namespace Heisenberg

variable {r : ℕ}

instance : Group (Heisenberg r) where
  one := ⟨0, 0, 0⟩
  mul g h := ⟨g.x + h.x, g.y + h.y, g.z + h.z + dot3 g.x h.y⟩
  inv g := ⟨-g.x, -g.y, -g.z + dot3 g.x g.y⟩
  mul_assoc g h k := by
    apply Heisenberg.ext
    · exact add_assoc _ _ _
    · exact add_assoc _ _ _
    · change (g.z + h.z + dot3 g.x h.y) + k.z + dot3 (g.x + h.x) k.y =
        g.z + (h.z + k.z + dot3 h.x k.y) + dot3 g.x (h.y + k.y)
      rw [dot3_add_left, dot3_add_right]
      abel
  one_mul g := by
    apply Heisenberg.ext
    · exact zero_add _
    · exact zero_add _
    · change 0 + g.z + dot3 0 g.y = g.z
      simp
  mul_one g := by
    apply Heisenberg.ext
    · exact add_zero _
    · exact add_zero _
    · change g.z + 0 + dot3 g.x 0 = g.z
      simp
  inv_mul_cancel g := by
    apply Heisenberg.ext
    · exact neg_add_cancel _
    · exact neg_add_cancel _
    · change (-g.z + dot3 g.x g.y) + g.z + dot3 (-g.x) g.y = 0
      simp

@[simp] theorem one_x : (1 : Heisenberg r).x = 0 := rfl
@[simp] theorem one_y : (1 : Heisenberg r).y = 0 := rfl
@[simp] theorem one_z : (1 : Heisenberg r).z = 0 := rfl
@[simp] theorem mul_x (g h : Heisenberg r) : (g * h).x = g.x + h.x := rfl
@[simp] theorem mul_y (g h : Heisenberg r) : (g * h).y = g.y + h.y := rfl
@[simp] theorem mul_z (g h : Heisenberg r) : (g * h).z = g.z + h.z + dot3 g.x h.y := rfl
@[simp] theorem inv_x (g : Heisenberg r) : g⁻¹.x = -g.x := rfl
@[simp] theorem inv_y (g : Heisenberg r) : g⁻¹.y = -g.y := rfl
@[simp] theorem inv_z (g : Heisenberg r) : g⁻¹.z = -g.z + dot3 g.x g.y := rfl

theorem card (r : ℕ) : Fintype.card (Heisenberg r) = 3 ^ (2 * r + 1) := by
  have he : Heisenberg r ≃ (Fin r → ZMod 3) × (Fin r → ZMod 3) × ZMod 3 :=
    { toFun := fun g => (g.x, g.y, g.z)
      invFun := fun g => ⟨g.1, g.2.1, g.2.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Fintype.card_congr he]
  simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ZMod.card]
  ring

theorem exponent_three (g : Heisenberg r) : g ^ 3 = 1 := by
  have hx : g.x + g.x + g.x = 0 := by
    ext i
    change g.x i + g.x i + g.x i = 0
    have h : (3 : ZMod 3) = 0 := by decide
    linear_combination h * g.x i
  have hy : g.y + g.y + g.y = 0 := by
    ext i
    change g.y i + g.y i + g.y i = 0
    have h : (3 : ZMod 3) = 0 := by decide
    linear_combination h * g.y i
  apply Heisenberg.ext
  · simpa only [pow_succ, pow_zero, one_mul, mul_x, one_x] using hx
  · simpa only [pow_succ, pow_zero, one_mul, mul_y, one_y] using hy
  · simp only [pow_succ, pow_zero, one_mul, mul_x, mul_z, dot3_add_left, one_z]
    have h : (3 : ZMod 3) = 0 := by decide
    linear_combination h * (g.z + dot3 g.x g.y)

/-- The central coordinate of the commutator is the symplectic area. -/
theorem commutator_formula (g h : Heisenberg r) :
    g * h * g⁻¹ * h⁻¹ = ⟨0, 0, dot3 g.x h.y - dot3 h.x g.y⟩ := by
  apply Heisenberg.ext
  · simp
  · simp
  · simp [dot3_add_left]; abel

def polarization (r : ℕ) : Subgroup (Heisenberg r) where
  carrier := {g | g.x = 0 ∧ g.z = 0}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := by
    rintro g h ⟨hgx, hgz⟩ ⟨hhx, hhz⟩
    simp [hgx, hgz, hhx, hhz]
  inv_mem' := by
    rintro g ⟨hgx, hgz⟩
    simp [hgx, hgz]

theorem polarization_card (r : ℕ) : Nat.card (polarization r) = 3 ^ r := by
  let e : polarization r ≃ (Fin r → ZMod 3) :=
    { toFun := fun g => g.val.y
      invFun := fun y => ⟨⟨0, y, 0⟩, rfl, rfl⟩
      left_inv := by
        intro g
        apply Subtype.ext
        apply Heisenberg.ext
        · exact g.property.1.symm
        · rfl
        · exact g.property.2.symm
      right_inv := fun _ => rfl }
  simpa [Nat.card_eq_fintype_card] using Nat.card_congr e

/-- Index `3^(r+1)` of the center-free polarization subgroup. -/
theorem polarization_index (r : ℕ) : (polarization r).index = 3 ^ (r + 1) := by
  have h := (polarization r).index_mul_card
  rw [polarization_card, Nat.card_eq_fintype_card, card] at h
  apply Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 3 ^ r)
  rw [h, ← pow_add]
  congr 1
  omega

theorem polarization_misses_centre (g : polarization r) (hy : g.val.y = 0) :
    g.val = 1 := by
  apply Heisenberg.ext
  · exact g.property.1
  · exact hy
  · exact g.property.2

theorem rank_four_degrees :
    (polarization 2).index = 27 ∧ Fintype.card (Heisenberg 2) = 243 := by
  rw [polarization_index, card]
  norm_num

end Heisenberg

end DleenMath.WeightedDivisionFlags
