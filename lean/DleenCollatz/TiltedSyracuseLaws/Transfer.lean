import DleenCollatz.TiltedSyracuseLaws.Information

/-!
# Transfer, uniform lift and total variation (P12, Lemma `lem:transfer`)

The transfer uses the full countable positive-gap PMF. The lift commutation
holds for arbitrary signed real arrays, not only the stationary law.
-/
noncomputable section
open Classical
open scoped BigOperators
namespace Collatz.TiltedSyracuseLaws.Transfer
open Arithmetic CylinderLaw DataProcessing Information

/-- Total variation norm of a finite signed measure. -/
def variation {α : Type*} [Fintype α] (f : α → ℝ) : ℝ := ∑ x, |f x|

/-- P12's uniform lift to the three children of each residue. -/
def uniformLift (n : ℕ) (f : Residue n → ℝ) : Residue (n + 1) → ℝ :=
  fun y => f (reduceResidue n y) / 3

/-- P12's full positive-gap transfer operator. -/
def transfer (p : PMF ℕ+) (n : ℕ) (f : Residue n → ℝ) : Residue (n + 1) → ℝ :=
  push (kernel p n) f

/-- Lemma `lem:transfer`(a): the actual cylinder recurrence. -/
theorem transfer_mass (p : PMF ℕ+) (n : ℕ) :
    transfer p n (Information.mass p n) = Information.mass p (n + 1) :=
  (mass_succ_push p n).symm

/-- Lemma `lem:transfer`(b), including signed measures and conductor zero. -/
theorem transfer_uniformLift (p : PMF ℕ+) (n : ℕ) (f : Residue n → ℝ) :
    transfer p (n + 1) (uniformLift n f) = uniformLift (n + 1) (transfer p n f) := by
  funext y
  change push (kernel p (n + 1)) (uniformLift n f) y =
    push (kernel p n) f (reduceResidue (n + 1) y) / 3
  rw [push_original_recurrence, push_original_recurrence, ← tsum_div_const]
  apply tsum_congr
  intro a
  by_cases ha : legal (n + 1) y a
  · have hb := (legal_reduce_iff n y a).mp ha
    rw [ite_eq_left ha, ite_eq_left hb]
    simp only [uniformLift, sourceChild_reduce n y a ha]
    ring
  · have hb : ¬ legal n (reduceResidue (n + 1) y) a :=
      fun hb => ha ((legal_reduce_iff n y a).mpr hb)
    simp [ha, hb]

/-- The uniform lift preserves total mass, including for signed inputs. -/
theorem uniformLift_mass (n : ℕ) (f : Residue n → ℝ) :
    (∑ y, uniformLift n f y) = ∑ x, f x := by
  rw [← Equiv.sum_comp (DigitRefinement.cellEquiv n), Fintype.sum_prod_type]
  simp only [uniformLift, DigitRefinement.reduceResidue_cellEquiv,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  apply Finset.sum_congr rfl
  intro z _
  ring

section FiniteKernel
variable {α β : Type*} [Fintype α] [Fintype β]

theorem push_mass (K : α → β → ℝ) (f : α → ℝ)
    (hK : ∀ x, (∑ y, K x y) = 1) : (∑ y, push K f y) = ∑ x, f x := by
  unfold push
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum, hK, mul_one]

/-- Lemma `lem:transfer`(c) for every finite Markov kernel. -/
theorem variation_push_le (K : α → β → ℝ) (f : α → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hK1 : ∀ x, (∑ y, K x y) = 1) :
    variation (push K f) ≤ variation f := by
  unfold variation push
  calc
    _ ≤ ∑ y, ∑ x, |f x * K x y| := Finset.sum_le_sum fun y _ =>
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ y, ∑ x, |f x| * K x y := by
      congr 1
      funext y
      apply Finset.sum_congr rfl
      intro x _
      rw [abs_mul, abs_of_nonneg (hK x y)]
    _ = ∑ x, |f x| := by
      rw [Finset.sum_comm]
      simp_rw [← Finset.mul_sum, hK1, mul_one]

theorem variation_push_eq_of_nonneg (K : α → β → ℝ) (f : α → ℝ)
    (hK : ∀ x y, 0 ≤ K x y) (hK1 : ∀ x, (∑ y, K x y) = 1)
    (hf : ∀ x, 0 ≤ f x) : variation (push K f) = variation f := by
  unfold variation
  simp_rw [abs_of_nonneg (push_nonneg K f hK hf _), abs_of_nonneg (hf _)]
  exact push_mass K f hK1

end FiniteKernel

theorem variation_transfer_le (p : PMF ℕ+) (n : ℕ) (f : Residue n → ℝ) :
    variation (transfer p n f) ≤ variation f :=
  variation_push_le _ f (kernel_nonneg p n) (kernel_row_mass p n)

theorem variation_transfer_eq_of_nonneg (p : PMF ℕ+) (n : ℕ)
    (f : Residue n → ℝ) (hf : ∀ x, 0 ≤ f x) :
    variation (transfer p n f) = variation f :=
  variation_push_eq_of_nonneg _ f (kernel_nonneg p n) (kernel_row_mass p n) hf

/-- The actual difference between a cylinder law and its uniform lift. -/
def increment (p : PMF ℕ+) (n : ℕ) : Residue (n + 1) → ℝ :=
  Information.mass p (n + 1) - uniformLift n (Information.mass p n)

/-- Proposition `prop:commute`: every actual increment is forwarded by `P`. -/
theorem transfer_increment (p : PMF ℕ+) (n : ℕ) :
    transfer p (n + 1) (increment p n) = increment p (n + 1) := by
  have h := transfer_uniformLift p n (Information.mass p n)
  rw [transfer_mass] at h
  funext y
  change push (kernel p (n + 1))
    (Information.mass p (n + 1) - uniformLift n (Information.mass p n)) y = _
  simp only [push, Pi.sub_apply, sub_mul, Finset.sum_sub_distrib]
  change transfer p (n + 1) (Information.mass p (n + 1)) y -
    transfer p (n + 1) (uniformLift n (Information.mass p n)) y = _
  rw [transfer_mass, h]
  rfl

theorem variation_increment_antitone (p : PMF ℕ+) :
    Antitone (fun n => variation (increment p n)) := by
  apply antitone_nat_of_succ_le
  intro n
  rw [← transfer_increment p n]
  exact variation_transfer_le p (n + 1) _

end Collatz.TiltedSyracuseLaws.Transfer
