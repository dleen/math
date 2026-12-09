import Mathlib

/-!
# P12: Ternary

Adapted from the author's `N03TernaryChiSquare` development, with local dependencies
and namespace. This module proves the finite/scalar statements independently of
the construction of the stationary 3-adic law. Checked on Lean/Mathlib 4.36.0.
-/

noncomputable section

open scoped BigOperators

namespace Collatz.TiltedSyracuseLaws.DigitChiSquare

/-- A real array on the three residue labels. -/
abbrev Ternary := Fin 3 → ℝ

/-- Nonnegative normalized ternary mass. -/
def IsProbability (p : Ternary) : Prop :=
  (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1

/-- The strictly positive uniform reference law. -/
def uniform : Ternary := fun _ => 1 / 3

/-- Pearson chi-square divergence from the uniform ternary law. -/
def chiSquare (p : Ternary) : ℝ :=
  3 * ∑ i, (p i - 1 / 3) ^ 2

/-- Cyclic convolution on residues modulo three, written without Fourier
characters or a choice of complex root of unity. -/
def convolution (p q : Ternary) : Ternary :=
  ![p 0 * q 0 + p 1 * q 2 + p 2 * q 1,
    p 0 * q 1 + p 1 * q 0 + p 2 * q 2,
    p 0 * q 2 + p 1 * q 1 + p 2 * q 0]

private theorem sum_three (f : Fin 3 → ℝ) :
    (∑ i, f i) = f 0 + f 1 + f 2 := by
  simp [Fin.sum_univ_succ]
  ring

theorem uniform_isProbability : IsProbability uniform := by
  constructor
  · intro i
    norm_num [uniform]
  · norm_num [uniform, Fin.sum_univ_succ]

theorem chiSquare_uniform : chiSquare uniform = 0 := by
  simp [chiSquare, uniform]

theorem chiSquare_nonneg (p : Ternary) : 0 ≤ chiSquare p := by
  unfold chiSquare
  exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => sq_nonneg _)

/-- This is the familiar normalized second-moment expression. -/
theorem chiSquare_eq_three_mul_sum_sq_sub_one (p : Ternary)
    (hp : (∑ i, p i) = 1) :
    chiSquare p = 3 * (∑ i, p i ^ 2) - 1 := by
  have hp' : p 0 + p 1 + p 2 = 1 := by simpa only [sum_three] using hp
  have hp2 : p 2 = 1 - p 0 - p 1 := by linarith
  simp only [chiSquare, sum_three]
  rw [hp2]
  ring

theorem sum_convolution (p q : Ternary) :
    (∑ i, convolution p q i) = (∑ i, p i) * (∑ i, q i) := by
  simp only [sum_three]
  simp [convolution]
  ring

theorem convolution_nonneg (p q : Ternary)
    (hp : ∀ i, 0 ≤ p i) (hq : ∀ i, 0 ≤ q i) :
    ∀ i, 0 ≤ convolution p q i := by
  have hp0 := hp 0
  have hp1 := hp 1
  have hp2 := hp 2
  have hq0 := hq 0
  have hq1 := hq 1
  have hq2 := hq 2
  intro i
  fin_cases i <;> dsimp [convolution] <;> positivity

theorem convolution_isProbability (p q : Ternary)
    (hp : IsProbability p) (hq : IsProbability q) :
    IsProbability (convolution p q) := by
  constructor
  · exact convolution_nonneg p q hp.1 hq.1
  · rw [sum_convolution, hp.2, hq.2, one_mul]

/-- The exact ternary identity. No nonnegativity or independence hypothesis
is needed for this polynomial identity on normalized real arrays. -/
theorem chiSquare_convolution (p q : Ternary)
    (hp : (∑ i, p i) = 1) (hq : (∑ i, q i) = 1) :
    chiSquare (convolution p q) = chiSquare p * chiSquare q / 2 := by
  have hp' : p 0 + p 1 + p 2 = 1 := by simpa only [sum_three] using hp
  have hq' : q 0 + q 1 + q 2 = 1 := by simpa only [sum_three] using hq
  have hp2 : p 2 = 1 - p 0 - p 1 := by linarith
  have hq2 : q 2 = 1 - q 0 - q 1 := by linarith
  simp only [chiSquare, sum_three]
  simp [convolution, hp2, hq2]
  ring

/-- Every digit carry, translation, or unit-induced permutation preserves
the uniform-reference divergence. -/
theorem chiSquare_permute (p : Ternary) (e : Equiv.Perm (Fin 3)) :
    chiSquare (fun i => p (e i)) = chiSquare p := by
  unfold chiSquare
  congr 1
  exact Equiv.sum_comp e (fun i => (p i - 1 / 3) ^ 2)

theorem chiSquare_le_two (p : Ternary) (hp : IsProbability p) :
    chiSquare p ≤ 2 := by
  have hs : (∑ i, p i ^ 2) ≤ ∑ i, p i := by
    apply Finset.sum_le_sum
    intro i _
    have hi : p i ≤ ∑ j, p j :=
      Finset.single_le_sum (fun j _ => hp.1 j) (Finset.mem_univ i)
    rw [hp.2] at hi
    nlinarith [hp.1 i]
  rw [hp.2] at hs
  rw [chiSquare_eq_three_mul_sum_sq_sub_one p hp.2]
  linarith

section FiniteMixture

variable {α : Type*} [Fintype α]

/-- A finite barycenter, with its weights exposed. -/
def mixture (w : α → ℝ) (p : α → Ternary) : Ternary :=
  fun i => ∑ j, w j * p j i

theorem mixture_isProbability (w : α → ℝ) (p : α → Ternary)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : (∑ j, w j) = 1)
    (hp : ∀ j, IsProbability (p j)) : IsProbability (mixture w p) := by
  classical
  constructor
  · intro i
    exact Finset.sum_nonneg fun j _ => mul_nonneg (hw0 j) ((hp j).1 i)
  · change (∑ i, ∑ j, w j * p j i) = 1
    calc
      _ = ∑ j, ∑ i, w j * p j i := by rw [Finset.sum_comm]
      _ = ∑ j, w j := by
        apply Finset.sum_congr rfl
        intro j _
        rw [← Finset.mul_sum, (hp j).2, mul_one]
      _ = 1 := hw1

/-- Weighted Jensen for a real square, proved with finite Cauchy--Schwarz.
The centering constant is arbitrary. -/
theorem sq_mixture_sub_le (w x : α → ℝ) (c : ℝ)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : (∑ j, w j) = 1) :
    ((∑ j, w j * x j) - c) ^ 2 ≤ ∑ j, w j * (x j - c) ^ 2 := by
  classical
  have hcenter : (∑ j, w j * (x j - c)) = (∑ j, w j * x j) - c := by
    simp_rw [mul_sub]
    rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hw1, one_mul]
  have hCauchy := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (r := fun j => w j * (x j - c)) (f := w)
    (g := fun j => w j * (x j - c) ^ 2)
    (Finset.univ : Finset α)
    (fun j _ => hw0 j)
    (fun j _ => mul_nonneg (hw0 j) (sq_nonneg (x j - c)))
    (fun j _ => le_of_eq (by ring))
  rw [hw1, one_mul, hcenter] at hCauchy
  exact hCauchy

/-- Chi-square convexity for finite probability weights. The component
arrays need not themselves be normalized for this Euclidean inequality. -/
theorem chiSquare_mixture_le (w : α → ℝ) (p : α → Ternary)
    (hw0 : ∀ j, 0 ≤ w j) (hw1 : (∑ j, w j) = 1) :
    chiSquare (mixture w p) ≤ ∑ j, w j * chiSquare (p j) := by
  classical
  unfold chiSquare mixture
  calc
    3 * (∑ i, ((∑ j, w j * p j i) - 1 / 3) ^ 2) ≤
        3 * ∑ i, ∑ j, w j * (p j i - 1 / 3) ^ 2 := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Finset.sum_le_sum
      intro i _
      exact sq_mixture_sub_le w (fun j => p j i) (1 / 3) hw0 hw1
    _ = 3 * ∑ j, ∑ i, w j * (p j i - 1 / 3) ^ 2 := by
      rw [Finset.sum_comm]
    _ = ∑ j, w j * (3 * ∑ i, (p j i - 1 / 3) ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      rw [← Finset.mul_sum]
      ring

/-- The actual coarse reference mass of one posterior row. -/
def rowMass (a : α → ℝ) : ℝ := ∑ j, a j

/-- Full posterior mixture. Zero reference rows are assigned the uniform
vector, so the conditional vector is defined at every row. -/
def posterior (a : α → ℝ) (p : α → Ternary) : Ternary :=
  if rowMass a = 0 then uniform else mixture (fun j => a j / rowMass a) p

theorem rowMass_nonneg (a : α → ℝ) (ha : ∀ j, 0 ≤ a j) :
    0 ≤ rowMass a := Finset.sum_nonneg fun j _ => ha j

theorem posterior_eq_uniform_of_rowMass_zero (a : α → ℝ) (p : α → Ternary)
    (ha : rowMass a = 0) : posterior a p = uniform := by
  simp [posterior, ha]

/-- For nonnegative joint masses, a zero reference row has no children. -/
theorem mass_eq_zero_of_rowMass_zero (a : α → ℝ)
    (ha0 : ∀ j, 0 ≤ a j) (ha : rowMass a = 0) : ∀ j, a j = 0 := by
  classical
  intro j
  have hj : a j ≤ rowMass a :=
    Finset.single_le_sum (fun k _ => ha0 k) (Finset.mem_univ j)
  rw [ha] at hj
  exact le_antisymm hj (ha0 j)

/-- Zero-reference contributions vanish explicitly, before division. -/
theorem posterior_loss_zero (a : α → ℝ) (p : α → Ternary)
    (ha : rowMass a = 0) : rowMass a * chiSquare (posterior a p) = 0 := by
  rw [ha, zero_mul]

theorem posterior_isProbability (a : α → ℝ) (p : α → Ternary)
    (ha0 : ∀ j, 0 ≤ a j) (hp : ∀ j, IsProbability (p j)) :
    IsProbability (posterior a p) := by
  classical
  by_cases ha : rowMass a = 0
  · rw [posterior_eq_uniform_of_rowMass_zero a p ha]
    exact uniform_isProbability
  · have hpos : 0 < rowMass a := lt_of_le_of_ne (rowMass_nonneg a ha0) (Ne.symm ha)
    have hsum : (∑ j, a j / rowMass a) = 1 := by
      rw [← Finset.sum_div]
      exact div_self ha
    simp only [posterior, ha, ite_false]
    exact mixture_isProbability _ p (fun j => div_nonneg (ha0 j) hpos.le) hsum hp

/-- Perspective convexity with all original masses, including zero rows. -/
theorem rowMass_mul_chiSquare_posterior_le (a : α → ℝ) (p : α → Ternary)
    (ha0 : ∀ j, 0 ≤ a j) :
    rowMass a * chiSquare (posterior a p) ≤ ∑ j, a j * chiSquare (p j) := by
  classical
  by_cases ha : rowMass a = 0
  · rw [posterior_loss_zero a p ha]
    exact Finset.sum_nonneg fun j _ => mul_nonneg (ha0 j) (chiSquare_nonneg (p j))
  · have hpos : 0 < rowMass a := lt_of_le_of_ne (rowMass_nonneg a ha0) (Ne.symm ha)
    have hsum : (∑ j, a j / rowMass a) = 1 := by
      rw [← Finset.sum_div]
      exact div_self ha
    have hconv := chiSquare_mixture_le (fun j => a j / rowMass a) p
      (fun j => div_nonneg (ha0 j) hpos.le) hsum
    calc
      rowMass a * chiSquare (posterior a p) =
          rowMass a * chiSquare (mixture (fun j => a j / rowMass a) p) := by
        simp only [posterior, ha, ite_false]
      _ ≤ rowMass a * ∑ j, (a j / rowMass a) * chiSquare (p j) :=
        mul_le_mul_of_nonneg_left hconv hpos.le
      _ = ∑ j, a j * chiSquare (p j) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro j _
        field_simp [ha]

end FiniteMixture

section PosteriorAveraging

variable {α ζ : Type*} [Fintype α] [Fintype ζ]

/-- Averaging the actual posterior rows returns the original joint masses.
No conditional independence is used. -/
theorem posterior_average_le (a : ζ → α → ℝ) (p : α → Ternary)
    (ha0 : ∀ z j, 0 ≤ a z j) :
    (∑ z, rowMass (a z) * chiSquare (posterior (a z) p)) ≤
      ∑ j, (∑ z, a z j) * chiSquare (p j) := by
  classical
  calc
    _ ≤ ∑ z, ∑ j, a z j * chiSquare (p j) := by
      apply Finset.sum_le_sum
      intro z _
      exact rowMass_mul_chiSquare_posterior_le (a z) p (ha0 z)
    _ = ∑ j, (∑ z, a z j) * chiSquare (p j) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro j _
      rw [Finset.sum_mul]

end PosteriorAveraging

section ConditionalConvolution

variable {α β ζ : Type*} [Fintype α] [Fintype β] [Fintype ζ]

/-- Finite conditional-convolution consumer. `a z (x,y)` is the complete
joint mass of the lower input pair and lower output. `hjoint` expresses
reassembly into the independent product weights. Each pair may have its own
known carry permutation. This proves the finite E5 bound, while leaving
identification of these arrays with 3-adic cylinders to the actual-law module.

No total-mass premise is required: the perspective inequality is homogeneous.
The normalized digit arrays may even be signed for the exact algebra. -/
theorem finite_conditional_convolution_le
    (a : ζ → (α × β) → ℝ) (u : α → ℝ) (v : β → ℝ)
    (p : α → Ternary) (q : β → Ternary)
    (carry : (α × β) → Equiv.Perm (Fin 3))
    (ha0 : ∀ z xy, 0 ≤ a z xy)
    (hp : ∀ x, (∑ i, p x i) = 1) (hq : ∀ y, (∑ i, q y i) = 1)
    (hjoint : ∀ x y, (∑ z, a z (x, y)) = u x * v y) :
    (∑ z, rowMass (a z) * chiSquare
      (posterior (a z) (fun xy i => convolution (p xy.1) (q xy.2) (carry xy i)))) ≤
      (∑ x, u x * chiSquare (p x)) * (∑ y, v y * chiSquare (q y)) / 2 := by
  classical
  calc
    _ ≤ ∑ xy, (∑ z, a z xy) * chiSquare
        (fun i => convolution (p xy.1) (q xy.2) (carry xy i)) :=
      posterior_average_le a _ ha0
    _ = ∑ x, ∑ y, (u x * v y) * (chiSquare (p x) * chiSquare (q y) / 2) := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      rw [hjoint x y, chiSquare_permute, chiSquare_convolution _ _ (hp x) (hq y)]
    _ = ∑ x, ∑ y, (u x * chiSquare (p x)) * (v y * chiSquare (q y)) * (1 / 2) := by
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      ring
    _ = (∑ x, u x * chiSquare (p x)) * (∑ y, v y * chiSquare (q y)) / 2 := by
      rw [Finset.sum_mul_sum]
      simp only [div_eq_mul_inv, one_mul]
      simp_rw [← Finset.sum_mul]

end ConditionalConvolution

end Collatz.TiltedSyracuseLaws.DigitChiSquare
