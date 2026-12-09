import Mathlib

/-! # Zero-safe finite chi-square data processing

Adapted from the distribution-independent argument in `N03RefinementInformation`.
The support hypothesis is explicit, including at zero reference mass.
-/
noncomputable section
namespace Collatz.TiltedSyracuseLaws.DataProcessing

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Finite chi-square relative energy. The support premise is kept separate. -/
def relativeEnergy (p m : α → ℝ) : ℝ := ∑ x, (p x - m x) ^ 2 / m x

/-- Full forward application of a finite kernel. -/
def push (K : α → β → ℝ) (p : α → ℝ) : β → ℝ := fun y => ∑ x, p x * K x y

omit [Fintype β] in
theorem push_nonneg (K : α → β → ℝ) (m : α → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hm : ∀ x, 0 ≤ m x) : ∀ y, 0 ≤ push K m y := by
  intro y
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hm x) (hK x y)

/-- Zero-safe Pearson chi-square data processing. The input may be signed,
provided it vanishes on every zero reference cell. Every kernel row retains
total mass one; no output-conditioned independence hypothesis is used. -/
theorem relativeEnergy_push_le (K : α → β → ℝ) (p m : α → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hK1 : ∀ x, (∑ y, K x y) = 1)
    (hm : ∀ x, 0 ≤ m x) (hsupport : ∀ x, m x = 0 → p x = 0) :
    relativeEnergy (push K p) (push K m) ≤ relativeEnergy p m := by
  have hlocal (y : β) :
      (push K p y - push K m y) ^ 2 / push K m y ≤
        ∑ x, ((p x - m x) ^ 2 / m x) * K x y := by
    have hR : push K p y - push K m y = ∑ x, (p x - m x) * K x y := by
      simp only [push, sub_mul, Finset.sum_sub_distrib]
    have hg : ∀ x, 0 ≤ ((p x - m x) ^ 2 / m x) * K x y :=
      fun x => mul_nonneg (div_nonneg (sq_nonneg _) (hm x)) (hK x y)
    by_cases hy : push K m y = 0
    · rw [hy, div_zero]
      exact Finset.sum_nonneg fun x _ => hg x
    · have hypos : 0 < push K m y :=
        lt_of_le_of_ne (push_nonneg K m hK hm y) (Ne.symm hy)
      apply (div_le_iff₀ hypos).mpr
      rw [hR]
      have hCS := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
        (r := fun x => (p x - m x) * K x y)
        (f := fun x => m x * K x y)
        (g := fun x => ((p x - m x) ^ 2 / m x) * K x y)
        (Finset.univ : Finset α)
        (fun x _ => mul_nonneg (hm x) (hK x y)) (fun x _ => hg x)
        (fun x _ => (show ((p x - m x) * K x y) ^ 2 ≤
          (m x * K x y) * (((p x - m x) ^ 2 / m x) * K x y) from by
            by_cases hx : m x = 0
            · rw [hsupport x hx, hx]
              norm_num
            · apply le_of_eq
              field_simp [hx]))
      change (∑ x, (p x - m x) * K x y) ^ 2 ≤
        push K m y * ∑ x, ((p x - m x) ^ 2 / m x) * K x y at hCS
      nlinarith only [hCS]
  unfold relativeEnergy
  calc
    _ ≤ ∑ y, ∑ x, ((p x - m x) ^ 2 / m x) * K x y :=
      Finset.sum_le_sum fun y _ => hlocal y
    _ = ∑ x, (p x - m x) ^ 2 / m x := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      rw [← Finset.mul_sum, hK1 x, mul_one]


end Collatz.TiltedSyracuseLaws.DataProcessing
