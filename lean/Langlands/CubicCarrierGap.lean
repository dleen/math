import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# An integer gap for two affine charges with fixed cubic allocations

This module proves an elementary gap between integer sites carrying the same
two cube-free allocations. No assertion about the number or distribution of
sites on an infinite Collatz trajectory is assumed or concluded.
-/

namespace Langlands.CubicCarrierGap

/-- Two distinct nonnegative integer cubes are separated by at least the
square of the smaller root. -/
theorem square_le_cube_gap {U V : ℕ} (h : V < U) :
    V ^ 2 ≤ U ^ 3 - V ^ 3 := by
  have hstep : V + 1 ≤ U := h
  have hpow := Nat.pow_le_pow_left hstep 3
  have hcube : V ^ 3 ≤ U ^ 3 := Nat.pow_le_pow_left (Nat.le_of_lt h) 3
  have hsub := Nat.sub_add_cancel hcube
  nlinarith

/-- Cubing the integer cube gap controls the square of the smaller cube. -/
theorem smaller_cube_sq_le_gap_cube {U V : ℕ} (h : V < U) :
    (V ^ 3) ^ 2 ≤ (U ^ 3 - V ^ 3) ^ 3 := by
  have hpow := Nat.pow_le_pow_left (square_le_cube_gap h) 3
  nlinarith only [hpow]

/-- The cross-product identity is sufficient for the stronger cubic gap.
The hypotheses `hcross` and `hsize` isolate the affine-charge arithmetic. -/
theorem cross_product_gap {A B Δ b₁ b₂ U V : ℕ}
    (hroot : V < U)
    (hcross : A * B * (U ^ 3 - V ^ 3) = Δ * (b₂ - b₁))
    (hsize : b₁ * b₂ ≤ A * B * V ^ 3) :
    A * B * (b₁ * b₂) ^ 2 ≤ Δ ^ 3 * (b₂ - b₁) ^ 3 := by
  have h₁ := Nat.pow_le_pow_left hsize 2
  have h₂ := Nat.mul_le_mul_left (A * B) h₁
  have h₃ := Nat.mul_le_mul_left ((A * B) ^ 3)
    (smaller_cube_sq_le_gap_cube hroot)
  calc
    A * B * (b₁ * b₂) ^ 2 ≤ (A * B) ^ 3 * (V ^ 3) ^ 2 := by
      nlinarith only [h₂]
    _ ≤ (A * B) ^ 3 * (U ^ 3 - V ^ 3) ^ 3 := h₃
    _ = Δ ^ 3 * (b₂ - b₁) ^ 3 := by
      calc
        _ = (A * B * (U ^ 3 - V ^ 3)) ^ 3 := by ring
        _ = (Δ * (b₂ - b₁)) ^ 3 := congrArg (fun n : ℕ => n ^ 3) hcross
        _ = _ := by ring

/-- A convenient quadratic gap, with the denominator cleared. -/
theorem quadratic_gap_of_cross_product {A B Δ b₁ b₂ U V : ℕ}
    (hb₂ : 0 < b₂) (hroot : V < U)
    (hcross : A * B * (U ^ 3 - V ^ 3) = Δ * (b₂ - b₁))
    (hsize : b₁ * b₂ ≤ A * B * V ^ 3) :
    A * B * b₁ ^ 2 ≤ Δ ^ 3 * b₂ := by
  have hg := cross_product_gap hroot hcross hsize
  have hd := Nat.pow_le_pow_left (Nat.sub_le b₂ b₁) 3
  have hbound := hg.trans (Nat.mul_le_mul_left (Δ ^ 3) hd)
  have hfactor : (A * B * b₁ ^ 2) * b₂ ^ 2 ≤ (Δ ^ 3 * b₂) * b₂ ^ 2 := by
    nlinarith only [hbound]
  exact Nat.le_of_mul_le_mul_right hfactor (pow_pos hb₂ 2)

/-- Two fixed cubic allocations of positively separated affine charges give
both the cubic and the simpler quadratic integer-site gap. Only the smaller
cross product needs a lower bound by the product of the sites. -/
theorem allocation_gaps {A B Δ b₁ b₂ s₁ s₂ t₁ t₂ u₁ u₂ v₁ v₂ : ℕ}
    (hb : b₁ < b₂) (hΔ : 0 < Δ)
    (hcross : s₂ * t₁ = s₁ * t₂ + Δ * (b₂ - b₁))
    (hs : b₁ ≤ s₁) (ht : b₂ ≤ t₂)
    (hs₁ : s₁ = A * u₁ ^ 3) (hs₂ : s₂ = A * u₂ ^ 3)
    (ht₁ : t₁ = B * v₁ ^ 3) (ht₂ : t₂ = B * v₂ ^ 3) :
    A * B * (b₁ * b₂) ^ 2 ≤ Δ ^ 3 * (b₂ - b₁) ^ 3 ∧
      A * B * b₁ ^ 2 ≤ Δ ^ 3 * b₂ := by
  have hscaled : A * B * (u₂ * v₁) ^ 3 =
      A * B * (u₁ * v₂) ^ 3 + Δ * (b₂ - b₁) := by
    calc
      _ = s₂ * t₁ := by rw [hs₂, ht₁]; ring
      _ = s₁ * t₂ + Δ * (b₂ - b₁) := hcross
      _ = _ := by rw [hs₁, ht₂]; ring
  have hroot : u₁ * v₂ < u₂ * v₁ := by
    by_contra hn
    have hp := Nat.mul_le_mul_left (A * B)
      (Nat.pow_le_pow_left (Nat.le_of_not_gt hn) 3)
    have hpos := Nat.mul_pos hΔ (Nat.sub_pos_of_lt hb)
    omega
  have heq : A * B * ((u₂ * v₁) ^ 3 - (u₁ * v₂) ^ 3) =
      Δ * (b₂ - b₁) := by
    rw [Nat.mul_sub_left_distrib]
    omega
  have hsize : b₁ * b₂ ≤ A * B * (u₁ * v₂) ^ 3 := by
    calc
      _ ≤ s₁ * t₂ := Nat.mul_le_mul hs ht
      _ = _ := by rw [hs₁, ht₂]; ring
  exact ⟨cross_product_gap hroot heq hsize,
    quadratic_gap_of_cross_product (Nat.zero_lt_of_lt hb) hroot heq hsize⟩

/-- The quadratic gap rules out a second site in the same dyadic block
as soon as `A * B * b₁ ≥ 2 * Δ³`. -/
theorem dyadic_gap_of_quadratic_gap {A B Δ b₁ b₂ : ℕ}
    (hΔ : 0 < Δ)
    (hgap : A * B * b₁ ^ 2 ≤ Δ ^ 3 * b₂)
    (hthreshold : 2 * Δ ^ 3 ≤ A * B * b₁) :
    2 * b₁ ≤ b₂ := by
  by_contra hn
  have hlt := Nat.mul_lt_mul_of_pos_left (Nat.lt_of_not_ge hn) (pow_pos hΔ 3)
  have hle := Nat.mul_le_mul_right b₁ hthreshold
  nlinarith only [hgap, hlt, hle]

/-- Explicit charges `b,d=b+2`; the affine determinant is two. -/
theorem bd_allocation_gaps {A B b₁ b₂ u₁ u₂ v₁ v₂ : ℕ}
    (hb : b₁ < b₂)
    (hb₁ : b₁ = A * u₁ ^ 3) (hb₂ : b₂ = A * u₂ ^ 3)
    (hd₁ : b₁ + 2 = B * v₁ ^ 3) (hd₂ : b₂ + 2 = B * v₂ ^ 3) :
    A * B * (b₁ * b₂) ^ 2 ≤ 8 * (b₂ - b₁) ^ 3 ∧
      A * B * b₁ ^ 2 ≤ 8 * b₂ := by
  have hsub := Nat.sub_add_cancel (Nat.le_of_lt hb)
  have hcross : b₂ * (b₁ + 2) = b₁ * (b₂ + 2) + 2 * (b₂ - b₁) := by
    nlinarith only [hsub]
  exact allocation_gaps hb (by decide) hcross (by rfl) (by omega)
    hb₁ hb₂ hd₁ hd₂

/-- The fixed `b,d` allocations cannot recur in the same dyadic block
once `A * B * b₁ ≥ 16`. -/
theorem bd_dyadic_gap {A B b₁ b₂ u₁ u₂ v₁ v₂ : ℕ}
    (hb : b₁ < b₂)
    (hb₁ : b₁ = A * u₁ ^ 3) (hb₂ : b₂ = A * u₂ ^ 3)
    (hd₁ : b₁ + 2 = B * v₁ ^ 3) (hd₂ : b₂ + 2 = B * v₂ ^ 3)
    (hthreshold : 16 ≤ A * B * b₁) :
    2 * b₁ ≤ b₂ := by
  exact dyadic_gap_of_quadratic_gap (Δ := 2) (by decide)
    (bd_allocation_gaps hb hb₁ hb₂ hd₁ hd₂).2 hthreshold

/-- Explicit charges `c=2b+9,z=3b-1`; the affine determinant is 29.
The labels `A,B` here allocate `z,c`, respectively. -/
theorem cz_allocation_gaps {A B b₁ b₂ u₁ u₂ v₁ v₂ : ℕ}
    (hb₁pos : 0 < b₁) (hb : b₁ < b₂)
    (hz₁ : 3 * b₁ - 1 = A * u₁ ^ 3) (hz₂ : 3 * b₂ - 1 = A * u₂ ^ 3)
    (hc₁ : 2 * b₁ + 9 = B * v₁ ^ 3) (hc₂ : 2 * b₂ + 9 = B * v₂ ^ 3) :
    A * B * (b₁ * b₂) ^ 2 ≤ 24389 * (b₂ - b₁) ^ 3 ∧
      A * B * b₁ ^ 2 ≤ 24389 * b₂ := by
  have hsub := Nat.sub_add_cancel (Nat.le_of_lt hb)
  have hz₁add : 3 * b₁ - 1 + 1 = 3 * b₁ := by omega
  have hz₂add : 3 * b₂ - 1 + 1 = 3 * b₂ := by omega
  have hcross : (3 * b₂ - 1) * (2 * b₁ + 9) =
      (3 * b₁ - 1) * (2 * b₂ + 9) + 29 * (b₂ - b₁) := by
    nlinarith only [hsub, hz₁add, hz₂add]
  exact allocation_gaps hb (by decide) hcross (by omega) (by omega)
    hz₁ hz₂ hc₁ hc₂

/-- The fixed `c,z` allocations cannot recur in the same dyadic block
once `A * B * b₁ ≥ 48778`. -/
theorem cz_dyadic_gap {A B b₁ b₂ u₁ u₂ v₁ v₂ : ℕ}
    (hb₁pos : 0 < b₁) (hb : b₁ < b₂)
    (hz₁ : 3 * b₁ - 1 = A * u₁ ^ 3) (hz₂ : 3 * b₂ - 1 = A * u₂ ^ 3)
    (hc₁ : 2 * b₁ + 9 = B * v₁ ^ 3) (hc₂ : 2 * b₂ + 9 = B * v₂ ^ 3)
    (hthreshold : 48778 ≤ A * B * b₁) :
    2 * b₁ ≤ b₂ := by
  exact dyadic_gap_of_quadratic_gap (Δ := 29) (by decide)
    (cz_allocation_gaps hb₁pos hb hz₁ hz₂ hc₁ hc₂).2 hthreshold

end Langlands.CubicCarrierGap
