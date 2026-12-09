import DleenCollatz.WholeDescentBenford.ErdosTuran
import DleenCollatz.WholeDescentBenford.Statistics

/-!
# Weighted Erdős–Turán for a finite restricted sample

Counting mass is divided by an arbitrary positive denominator. This includes
word-restricted empirical measures with no atoms. The absolute constant is 12.
-/

namespace Collatz.WholeDescentBenford

open Finset
open scoped Classical

private theorem finite_sum_enumerate {ι A : Type*} [AddCommMonoid A]
    (s : Finset ι) (f : ι → A) :
    ∑ k ∈ range s.card, (if hk : k < s.card then
      f (s.equivFin.symm ⟨k, hk⟩) else 0) = ∑ i ∈ s, f i := by
  rw [← Fin.sum_univ_eq_sum_range]
  simpa only [Fin.isLt, dite_true] using (Equiv.sum_comp s.equivFin.symm (fun i : s => f i)).trans
    (Finset.sum_attach s f)

/-- Unnormalized extreme discrepancy of any finite sample in `[0,1)`. -/
theorem finite_erdos_turan {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, x i ∈ Set.Ico (0 : ℝ) 1)
    (H : ℕ) (hH : 0 < H) (a b : ℝ) (hab : UnitInterval a b) :
    |(∑ i ∈ s, if a ≤ x i ∧ x i < b then (1 : ℝ) else 0) -
        s.card * (b - a)| ≤
      12 * ((s.card : ℝ) / (H + 1) + ∑ h ∈ range H,
        ‖∑ i ∈ s, Complex.exp (2 * Real.pi * Complex.I * ((h + 1 : ℕ) : ℂ) * x i)‖ /
          (h + 1)) := by
  by_cases hs : s.card = 0
  · have he : s = ∅ := card_eq_zero.mp hs
    simp [he]
  have hspos : 0 < s.card := Nat.pos_of_ne_zero hs
  let y : ℕ → ℝ := fun k => if hk : k < s.card then x (s.equivFin.symm ⟨k, hk⟩) else 0
  have hy (k : ℕ) : y k ∈ Set.Ico (0 : ℝ) 1 := by
    dsimp [y]
    split_ifs with hk
    · exact hx _ (s.equivFin.symm ⟨k, hk⟩).property
    · norm_num
  let z : ℕ → UnitAddCircle := fun k => (y k : UnitAddCircle)
  have hz (k : ℕ) : ET.ndUnitRep (z k) = y k := ET.ndUnitRep_coe _ (hy k)
  have hcdf (t : ℝ) : ET.ndStrictEmpiricalCDF s.card z t =
      (s.card : ℝ)⁻¹ * ∑ i ∈ s, if x i < t then (1 : ℝ) else 0 := by
    unfold ET.ndStrictEmpiricalCDF
    simp only [hz, ← sum_boole]
    congr 1
    convert finite_sum_enumerate s (fun i => if x i < t then (1 : ℝ) else 0) using 1
    apply sum_congr rfl
    intro k hk
    simp [y, mem_range.mp hk]
  have hchar (h : ℕ) : ET.ndEmpiricalCharacterAverage s.card z ((h + 1 : ℕ) : ℤ) =
      (s.card : ℂ)⁻¹ * ∑ i ∈ s,
        Complex.exp (2 * Real.pi * Complex.I * ((h + 1 : ℕ) : ℂ) * x i) := by
    unfold ET.ndEmpiricalCharacterAverage
    congr 1
    convert finite_sum_enumerate s (fun i =>
      Complex.exp (2 * Real.pi * Complex.I * ((h + 1 : ℕ) : ℂ) * x i)) using 1
    apply sum_congr rfl
    intro k hk
    simp only [mem_range.mp hk, dite_true, z, fourier_coe_apply,
      y]
    congr 1
    push_cast
    ring
  have ha := ET.abs_ndStrictEmpiricalError_le_erdosTuran s.card H z hspos hH a
    ⟨hab.1, hab.2.1.trans hab.2.2⟩
  have hb := ET.abs_ndStrictEmpiricalError_le_erdosTuran s.card H z hspos hH b
    ⟨hab.1.trans hab.2.1, hab.2.2⟩
  have hcount : (∑ i ∈ s, if a ≤ x i ∧ x i < b then (1 : ℝ) else 0) =
      (∑ i ∈ s, if x i < b then (1 : ℝ) else 0) -
        ∑ i ∈ s, if x i < a then (1 : ℝ) else 0 := by
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i hi
    split_ifs <;> simp_all <;> grind [hab.2.1]
  let S : ℝ := ∑ h ∈ range H,
    ‖∑ i ∈ s, Complex.exp (2 * Real.pi * Complex.I * ((h + 1 : ℕ) : ℂ) * x i)‖ / (h + 1)
  have hS : 0 ≤ S := sum_nonneg (by intros; positivity)
  have hnorm : (∑ h ∈ range H,
      1 / ((h + 1 : ℕ) : ℝ) * ‖ET.ndEmpiricalCharacterAverage s.card z ((h + 1 : ℕ) : ℤ)‖) =
      (s.card : ℝ)⁻¹ * S := by
    rw [mul_sum]
    apply sum_congr rfl
    intro h hh
    rw [hchar, norm_mul, norm_inv, Complex.norm_natCast]
    push_cast
    ring
  rw [hnorm] at ha hb
  have herr : |(s.card : ℝ)⁻¹ *
      ((∑ i ∈ s, if a ≤ x i ∧ x i < b then (1 : ℝ) else 0) - s.card * (b - a))| ≤
      12 / ((H + 1 : ℕ) : ℝ) + (8 / Real.pi) * ((s.card : ℝ)⁻¹ * S) := by
    have habs := abs_sub (ET.ndStrictEmpiricalError s.card z b)
      (ET.ndStrictEmpiricalError s.card z a)
    rw [ET.ndStrictEmpiricalError, ET.ndStrictEmpiricalError, hcdf, hcdf] at habs
    have heq : (s.card : ℝ)⁻¹ *
        ((∑ i ∈ s, if a ≤ x i ∧ x i < b then (1 : ℝ) else 0) - s.card * (b - a)) =
        ((s.card : ℝ)⁻¹ * (∑ i ∈ s, if x i < b then (1 : ℝ) else 0) - b) -
        ((s.card : ℝ)⁻¹ * (∑ i ∈ s, if x i < a then (1 : ℝ) else 0) - a) := by
      rw [hcount]
      field_simp
      ring
    rw [heq]
    rw [ET.ndStrictEmpiricalError, hcdf] at ha hb
    exact habs.trans ((add_le_add hb ha).trans_eq (by ring))
  rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ (s.card : ℝ)⁻¹)] at herr
  have hcpos : (0 : ℝ) < s.card := Nat.cast_pos.mpr hspos
  have hpi : 8 / Real.pi ≤ (12 : ℝ) := by
    apply (div_le_iff₀ Real.pi_pos).mpr
    linarith [Real.pi_gt_three]
  change _ ≤ 12 * ((s.card : ℝ) / (H + 1) + S)
  have hm := mul_le_mul_of_nonneg_left herr hcpos.le
  have hsne : (s.card : ℝ) ≠ 0 := hcpos.ne'
  have hm' : |(∑ i ∈ s, if a ≤ x i ∧ x i < b then (1 : ℝ) else 0) - s.card * (b - a)| ≤
      12 * ((s.card : ℝ) / (H + 1)) + (8 / Real.pi) * S := by
    convert hm using 1 <;> push_cast <;> field_simp
  nlinarith

/-- Weighted ET with arbitrary comparison mass, including an empty restriction.
The denominator is the size of the full sample, not the restricted sample. -/
theorem weighted_erdos_turan {ι : Type*} (s : Finset ι) (x : ι → ℝ)
    (hx : ∀ i ∈ s, x i ∈ Set.Ico (0 : ℝ) 1)
    (N c : ℝ) (hN : 0 < N) (H : ℕ) (hH : 0 < H)
    (a b : ℝ) (hab : UnitInterval a b) :
    |(∑ i ∈ s, if a ≤ x i ∧ x i < b then (1 : ℝ) else 0) / N - c * (b - a)| ≤
      |(s.card : ℝ) / N - c| + 12 *
        (((s.card : ℝ) / N) / (H + 1) + ∑ h ∈ range H,
          ‖(∑ i ∈ s, Complex.exp
            (2 * Real.pi * Complex.I * ((h + 1 : ℕ) : ℂ) * x i)) / (N : ℂ)‖ / (h + 1)) := by
  have h := div_le_div_of_nonneg_right (finite_erdos_turan s x hx H hH a b hab) hN.le
  have hsum : (∑ h ∈ range H,
      ‖(∑ i ∈ s, Complex.exp
        (2 * Real.pi * Complex.I * ((h + 1 : ℕ) : ℂ) * x i)) / (N : ℂ)‖ / (h + 1)) =
      (∑ h ∈ range H,
        ‖∑ i ∈ s, Complex.exp
          (2 * Real.pi * Complex.I * ((h + 1 : ℕ) : ℂ) * x i)‖ / (h + 1)) / N := by
    rw [sum_div]
    apply sum_congr rfl
    intro k hk
    rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hN]
    ring
  rw [hsum]
  have hmain : |(∑ i ∈ s, if a ≤ x i ∧ x i < b then (1 : ℝ) else 0) / N -
        ((s.card : ℝ) / N) * (b - a)| ≤
      12 * (((s.card : ℝ) / N) / (H + 1) +
        (∑ h ∈ range H, ‖∑ i ∈ s, Complex.exp
          (2 * Real.pi * Complex.I * ((h + 1 : ℕ) : ℂ) * x i)‖ / (h + 1)) / N) := by
    have heq : (∑ i ∈ s, if a ≤ x i ∧ x i < b then (1 : ℝ) else 0) / N -
        ((s.card : ℝ) / N) * (b - a) =
        ((∑ i ∈ s, if a ≤ x i ∧ x i < b then (1 : ℝ) else 0) - s.card * (b - a)) / N := by ring
    rw [heq, abs_div, abs_of_pos hN]
    exact h.trans_eq (by ring)
  have hlen : |b - a| ≤ 1 := by rw [abs_of_nonneg (sub_nonneg.mpr hab.2.1)]; linarith [hab.1, hab.2.2]
  calc
    _ = |((∑ i ∈ s, if a ≤ x i ∧ x i < b then (1 : ℝ) else 0) / N -
        ((s.card : ℝ) / N) * (b - a)) + (((s.card : ℝ) / N - c) * (b - a))| := by congr 1; ring
    _ ≤ |(∑ i ∈ s, if a ≤ x i ∧ x i < b then (1 : ℝ) else 0) / N -
        ((s.card : ℝ) / N) * (b - a)| + |((s.card : ℝ) / N - c) * (b - a)| := abs_add_le _ _
    _ ≤ _ := by rw [abs_mul]; nlinarith [mul_le_mul_of_nonneg_left hlen (abs_nonneg ((s.card : ℝ) / N - c))]

end Collatz.WholeDescentBenford
