import Langlands.HypersurfaceConstant.Bounds

/-! The separating functional in Theorem D. The published-catalog census and
the inverse-degree Fourier enclosure are inputs to the separation theorem. -/

namespace Langlands.HypersurfaceConstant

open Finset
open scoped BigOperators

def priceCore : List ℤ :=
  [-10,-7,-5,-4,-3,0,0,1,2,4,5,6,7,8,9,10,11,12,12,13,13,13,15,15,15,16,15,16,
   15,16,17,17,17,17,18,18,18,18,18,19,18,19,19,19,20,19,20,19,20,20,20,10,10,10,10]

def price (i : ℕ) : ℤ := priceCore[(i - 1) / 2]?.getD 29

theorem price_negative_total : (priceCore.filter (· < 0)).sum = -29 := by decide +kernel

theorem price_tail {i : ℕ} (h : 111 ≤ i) : price i = 29 := by
  unfold price
  have hlen : priceCore.length = 55 := by decide
  rw [List.getElem?_eq_none (by rw [hlen]; omega)]
  rfl

/-- Finite support of a combination suffices, including for the infinite supplier families. -/
theorem separating_functional {ι : Type*} [DecidableEq ι]
    (catalog : Finset ι) (weights : Finset ℕ) (support : ι → Finset ℕ)
    (m : ι → ℝ) (y : ℕ → ℝ) (h : ℕ → ℝ)
    (hm : ∀ f ∈ catalog, 0 ≤ m f)
    (hs : ∀ f ∈ catalog, support f ⊆ weights)
    (hcol : ∀ f ∈ catalog, 0 ≤ ∑ i ∈ support f, y i)
    (hsupply : ∀ i ∈ weights, h i = ∑ f ∈ catalog with i ∈ support f, m f) :
    0 ≤ ∑ i ∈ weights, y i * h i := by
  calc
    0 ≤ ∑ f ∈ catalog, m f * ∑ i ∈ support f, y i :=
      sum_nonneg fun f hf => mul_nonneg (hm f hf) (hcol f hf)
    _ = ∑ i ∈ weights, y i * h i := by
      calc
        _ = ∑ f ∈ catalog, ∑ i ∈ weights, if i ∈ support f then y i * m f else 0 := by
          apply sum_congr rfl
          intro f hf
          rw [mul_sum, ← sum_filter, filter_mem_eq_inter, inter_eq_right.mpr (hs f hf)]
          apply sum_congr rfl
          intro i _
          exact mul_comm _ _
        _ = _ := by
          rw [sum_comm]
          apply sum_congr rfl
          intro i hi
          rw [hsupply i hi, mul_sum, sum_filter]

theorem moment_from_catalog {ι : Type*} [DecidableEq ι]
    (catalog : Finset ι) (weights : Finset ℕ) (support : ι → Finset ℕ)
    (m : ι → ℝ) (h : ℕ → ℝ)
    (hm : ∀ f ∈ catalog, 0 ≤ m f)
    (hs : ∀ f ∈ catalog, support f ⊆ weights)
    (hcol : ∀ f ∈ catalog, 121 * ((support f).card : ℝ) ≤ ∑ i ∈ support f, (i : ℝ)^2)
    (hsupply : ∀ i ∈ weights, h i = ∑ f ∈ catalog with i ∈ support f, m f) :
    121 * (∑ i ∈ weights, h i) ≤ ∑ i ∈ weights, (i : ℝ)^2 * h i := by
  have hc (f) (hf : f ∈ catalog) : 0 ≤ ∑ i ∈ support f, ((i : ℝ)^2 - 121) := by
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, mul_comm ((support f).card : ℝ)]
    exact sub_nonneg.mpr (hcol f hf)
  have hsep := separating_functional catalog weights support m
    (fun i => (i : ℝ)^2 - 121) h hm hs hc hsupply
  simp only [sub_mul, sum_sub_distrib, ← mul_sum] at hsep
  exact sub_nonneg.mp hsep

theorem variance_ratio_gate {R variance : ℝ} (h₁ : 121 ≤ variance)
    (h₂ : variance ≤ R / 3 + 2 / 3) : 361 ≤ R := by linarith

noncomputable section

def positiveHodgeWeights (n : ℕ) : Finset ℕ :=
  (range n).filter fun i => i % 2 = 1

def hodgePrice (n d : ℕ) : ℝ :=
  ∑ i ∈ positiveHodgeWeights n, (price i : ℝ) * (hodgeMultiplicity n d i : ℝ)

structure PriceEnclosure : Prop where
  negative : ∀ n d : ℕ, 3 ≤ n → 3 ≤ d → n % 2 = 1 →
    361 ≤ ratio n d → ratio n d < 865800 / 937 → hodgePrice n d < 0

theorem theorem_D_catalog_lower {ι : Type*} [DecidableEq ι] {n d : ℕ}
    (hn : 3 ≤ n) (hd : 3 ≤ d) (odd : n % 2 = 1)
    (catalog : Finset ι) (support : ι → Finset ℕ) (m : ι → ℝ)
    (hm : ∀ f ∈ catalog, 0 ≤ m f)
    (hs : ∀ f ∈ catalog, support f ⊆ positiveHodgeWeights n)
    (hcol : ∀ f ∈ catalog, 0 ≤ ∑ i ∈ support f, (price i : ℝ))
    (hsupply : ∀ i ∈ positiveHodgeWeights n,
      (hodgeMultiplicity n d i : ℝ) = ∑ f ∈ catalog with i ∈ support f, m f)
    (varianceConsequence : 361 ≤ ratio n d) (certificate : PriceEnclosure) :
    (865800 : ℝ) / 937 ≤ ratio n d := by
  by_contra! hr
  have hp : 0 ≤ hodgePrice n d := separating_functional catalog (positiveHodgeWeights n)
    support m (fun i => (price i : ℝ)) (fun i => (hodgeMultiplicity n d i : ℝ)) hm hs hcol hsupply
  exact (not_lt_of_ge hp) (certificate.negative n d hn hd odd varianceConsequence hr)

end

end Langlands.HypersurfaceConstant
