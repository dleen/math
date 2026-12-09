import Langlands.SyracuseMeasureBook.Peak

/-!
# Paper 25: the Syracuse-cylinder to fibre-count transfer

`compatibleGapPrefixes` is the reversed-positive-gap parametrization: its
length is the odd count and its total clock is at most the binary horizon.
The unused initial zeros are the slack. The arbitrary-parameter transfer is
proved, then instantiated with the existing library's peak theorem at `8/15`.
The stronger `1637/2500` estimate is exposed as a proposition, not asserted.
-/

namespace Collatz.PrescribedContinuations

open Finset
open Langlands.SyracuseMeasureBook

noncomputable def compatibleGapPrefixes (k m : ℕ) (x : ℤ_[3]) :
    Finset (Fin k → ℕ) := by
  classical
  exact (range (m+1)).biUnion fun t => clockWords k t x

theorem mem_compatibleGapPrefixes {k m : ℕ} {x : ℤ_[3]} {a : Fin k → ℕ} :
    a ∈ compatibleGapPrefixes k m x ↔
      (∑ i, a i) ≤ m ∧ (∀ i, 0 < a i) ∧ wordCompat k (List.ofFn a) x := by
  classical
  simp only [compatibleGapPrefixes, mem_biUnion, mem_range, mem_clockWords]
  constructor
  · rintro ⟨t,ht,hs,hp,hc⟩
    exact ⟨by omega, hp, hc⟩
  · rintro ⟨hs,hp,hc⟩
    exact ⟨∑ i, a i, by omega, rfl, hp, hc⟩

/-- The exact hypothesis supplied by a uniform peak theorem. -/
def UniformPeak (r C : ℝ) : Prop :=
  ∀ k : ℕ, ∀ x : ℤ_[3], cylMass r k x ≤ C*(1-r)^k

/-- Each positive gap prefix uses at least this much geometric mass. -/
theorem gap_prefix_weight_lower {r : ℝ} (hr : 0 < r) (hr' : r < 1)
    {k m : ℕ} {a : Fin k → ℕ} (hp : ∀ i, 0 < a i) (hm : ∑ i, a i ≤ m) :
    (1-r)^k * r^(m-k) ≤ tupleWeight r a := by
  rw [tupleWeight_formula, ite_eq_left hp]
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one hr.le hr'.le (Nat.sub_le_sub_right hm k))
    (pow_nonneg (by linarith) k)

/-- The proof of Theorem `three:peak-fibre` after the reversed-gap encoding:
finite disjoint events are bounded by one cylinder and the split mass cancels. -/
theorem gap_fibre_bound {r C : ℝ} (hr : 0 < r) (hr' : r < 1)
    (hpeak : UniformPeak r C) (k m : ℕ) (x : ℤ_[3]) :
    ((compatibleGapPrefixes k m x).card : ℝ) ≤ C / r^(m-k) := by
  classical
  let S := compatibleGapPrefixes k m x
  let f := fun a : Fin k → ℕ =>
    if wordCompat k (List.ofFn a) x then tupleWeight r a else 0
  have hs : Summable f := wordProb_summable hr hr' _
  have hsum : ∑ a ∈ S, tupleWeight r a ≤ cylMass r k x := by
    rw [cylMass_eq_wordProb hr hr']
    change _ ≤ ∑' a, f a
    calc
      _ = ∑ a ∈ S, f a := sum_congr rfl fun a ha => by
        simp only [f, ite_eq_left (mem_compatibleGapPrefixes.mp ha).2.2]
      _ ≤ _ := hs.sum_le_tsum S (fun a _ => by
        dsimp [f]; split_ifs <;> first | exact tupleWeight_nonneg hr hr' a | rfl)
  have hl : (S.card : ℝ) * ((1-r)^k * r^(m-k)) ≤ ∑ a ∈ S, tupleWeight r a := by
    calc
      _ = ∑ _a ∈ S, (1-r)^k * r^(m-k) := by simp
      _ ≤ _ := sum_le_sum fun a ha =>
        gap_prefix_weight_lower hr hr' (mem_compatibleGapPrefixes.mp ha).2.1
          (mem_compatibleGapPrefixes.mp ha).1
  apply (le_div_iff₀ (pow_pos hr _)).mpr
  have h := hl.trans (hsum.trans (hpeak k x))
  exact (mul_le_mul_iff_right₀ (pow_pos (sub_pos.mpr hr') k)).mp (by
    nlinarith only [h])

/-- An unconditional instantiation using the peak estimate currently proved
by `SyracuseMeasureBook`. -/
theorem gap_fibre_bound_eight_fifteenths :
    ∃ C : ℝ, 0 < C ∧ ∀ k m : ℕ, ∀ x : ℤ_[3],
      ((compatibleGapPrefixes k m x).card : ℝ) ≤ C / (8/15 : ℝ)^(m-k) := by
  obtain ⟨C,hC,hpeak⟩ := cylMass_max_asymp
  exact ⟨C,hC,fun k m x => gap_fibre_bound (by norm_num) (by norm_num)
    (fun j y => (hpeak (r := 8/15) (by norm_num) le_rfl j).2 y) k m x⟩

/-- The paper's sharper constant is conditional on precisely its missing
peak estimate. No additional analytic assumption is hidden in the transfer. -/
theorem gap_fibre_bound_paper_constant {C : ℝ}
    (hpeak : UniformPeak (1637/2500) C) (k m : ℕ) (x : ℤ_[3]) :
    ((compatibleGapPrefixes k m x).card : ℝ) ≤ C / (1637/2500 : ℝ)^(m-k) :=
  gap_fibre_bound (by norm_num) (by norm_num) hpeak k m x

end Collatz.PrescribedContinuations
