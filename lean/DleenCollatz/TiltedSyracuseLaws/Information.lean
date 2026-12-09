import DleenCollatz.TiltedSyracuseLaws.CylinderLaw
import DleenCollatz.TiltedSyracuseLaws.DigitRefinement

/-! # Transfer and monotone refinement information (P12)

Adapted from `N03GeneralInformation`, keeping the full positive-gap PMF and
zero-reference support bookkeeping. No criterion or density conclusion is
assumed here.
-/
noncomputable section
open Classical
open scoped BigOperators ENNReal
namespace Collatz.TiltedSyracuseLaws.Information
open Arithmetic CylinderLaw DataProcessing DigitRefinement

def mass (p : PMF ℕ+) (n : ℕ) (u : Residue n) : ℝ :=
  (law p n u).toReal

def reference (p : PMF ℕ+) (n : ℕ) (u : Residue (n + 1)) : ℝ :=
  mass p n (reduceResidue n u) / 3

def information (p : PMF ℕ+) (n : ℕ) : ℝ :=
  ∑ u : Residue (n + 1),
    (mass p (n + 1) u - reference p n u) ^ 2 / reference p n u

theorem mass_nonneg (p : PMF ℕ+) (n : ℕ) (u : Residue n) : 0 ≤ mass p n u :=
  CylinderLaw.law_real_nonneg p n u

theorem mass_sum (p : PMF ℕ+) (n : ℕ) : (∑ u : Residue n, mass p n u) = 1 := by
  exact CylinderLaw.law_real_mass p n

theorem reference_nonneg (p : PMF ℕ+) (n : ℕ) (u : Residue (n + 1)) :
    0 ≤ reference p n u := div_nonneg (mass_nonneg p n _) (by norm_num)

theorem zero_reference_mass (p : PMF ℕ+) (n : ℕ) (u : Residue (n + 1))
    (hu : reference p n u = 0) : mass p (n + 1) u = 0 := by
  have hc : mass p n (reduceResidue n u) = 0 := by
    unfold reference at hu
    linarith
  have hb : mass p (n + 1) u ≤ ∑ v : Residue (n + 1),
      if reduceResidue n v = reduceResidue n u then mass p (n + 1) v else 0 := by
    have h := Finset.single_le_sum
      (f := fun v : Residue (n + 1) =>
        if reduceResidue n v = reduceResidue n u then mass p (n + 1) v else 0)
      (fun v _ => by
        split_ifs
        · exact mass_nonneg p (n + 1) v
        · exact le_rfl)
      (Finset.mem_univ u)
    simpa only [ite_true] using h
  have hchild := CylinderLaw.law_child_real_mass p n (reduceResidue n u)
  change (∑ v : Residue (n + 1),
    if reduceResidue n v = reduceResidue n u then mass p (n + 1) v else 0) =
      mass p n (reduceResidue n u) at hchild
  rw [hchild] at hb
  exact le_antisymm (hb.trans_eq hc) (mass_nonneg p (n + 1) u)

theorem information_nonneg (p : PMF ℕ+) (n : ℕ) : 0 ≤ information p n := by
  exact Finset.sum_nonneg fun u _ =>
    div_nonneg (sq_nonneg _) (reference_nonneg p n u)

def kernel (p : PMF ℕ+) (n : ℕ) (x : Residue n) (y : Residue (n + 1)) : ℝ :=
  ((p.map (step n x)) y).toReal

theorem kernel_nonneg (p : PMF ℕ+) (n : ℕ) (x : Residue n) (y : Residue (n + 1)) :
    0 ≤ kernel p n x y := ENNReal.toReal_nonneg

theorem kernel_row_mass (p : PMF ℕ+) (n : ℕ) (x : Residue n) :
    (∑ y, kernel p n x y) = 1 := by
  unfold kernel
  rw [← ENNReal.toReal_sum (fun y _ => PMF.apply_ne_top _ _)]
  have h : (∑ y : Residue (n + 1), p.map (step n x) y) = 1 := by
    simpa only [tsum_fintype] using PMF.tsum_coe (p.map (step n x))
  rw [h]
  rfl

theorem mass_succ_push (p : PMF ℕ+) (n : ℕ) :
    mass p (n + 1) = push (kernel p n) (mass p n) := by
  funext y
  unfold mass push kernel
  rw [law, PMF.bind_apply, tsum_fintype, ENNReal.toReal_sum]
  · simp only [ENNReal.toReal_mul]
  · intro x _
    exact ENNReal.mul_ne_top (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _)

theorem gap_real_summable (p : PMF ℕ+) : Summable (fun a : ℕ+ => (p a).toReal) := by
  apply ENNReal.summable_toReal
  rw [PMF.tsum_coe]
  exact ENNReal.one_ne_top

theorem kernel_apply_real (p : PMF ℕ+) (n : ℕ) (x : Residue n) (y : Residue (n + 1)) :
    kernel p n x y = ∑' a : ℕ+, if y = step n x a then (p a).toReal else 0 := by
  rw [kernel, PMF.map_apply, ENNReal.tsum_toReal_eq]
  · apply tsum_congr
    intro a
    split_ifs <;> rfl
  · intro a
    split_ifs
    · exact PMF.apply_ne_top _ _
    · exact ENNReal.zero_ne_top

theorem push_original_recurrence (p : PMF ℕ+) (n : ℕ) (f : Residue n → ℝ)
    (y : Residue (n + 1)) :
    push (kernel p n) f y = ∑' a : ℕ+, (p a).toReal *
      (if legal n y a then f (sourceChild n y a) else 0) := by
  have hs (x : Residue n) :
      Summable (fun a : ℕ+ => if y = step n x a then (p a).toReal else 0) := by
    apply (gap_real_summable p).of_nonneg_of_le
    · intro a
      split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
    · intro a
      split_ifs
      · exact le_rfl
      · exact ENNReal.toReal_nonneg
  unfold push
  simp only [kernel_apply_real, ← tsum_mul_left]
  rw [← Summable.tsum_finsetSum (fun x _ => (hs x).mul_left (f x))]
  apply tsum_congr
  intro a
  by_cases ha : legal n y a
  · rw [ite_eq_left ha, Finset.sum_eq_single (sourceChild n y a)]
    · rw [ite_eq_left (sourceChild_spec n y a ha).symm]
      exact mul_comm _ _
    · intro x _ hx
      have hne : y ≠ step n x a := by
        intro he
        exact hx (sourceChild_unique n y a x he.symm).symm
      rw [ite_eq_right hne, mul_zero]
    · simp
  · rw [ite_eq_right ha, mul_zero]
    apply Finset.sum_eq_zero
    intro x _
    have hne : y ≠ step n x a := fun he => ha ⟨x, he.symm⟩
    rw [ite_eq_right hne, mul_zero]

theorem reference_succ_push (p : PMF ℕ+) (n : ℕ) :
    reference p (n + 1) = push (kernel p (n + 1)) (reference p n) := by
  funext y
  rw [reference]
  change CylinderLaw.mass p (n + 1) (reduceResidue (n + 1) y) / 3 = _
  rw [CylinderLaw.law_recurrence_real, ← tsum_div_const,
    push_original_recurrence]
  apply tsum_congr
  intro a
  by_cases ha : legal (n + 1) y a
  · have hb := (legal_reduce_iff n y a).mp ha
    rw [ite_eq_left hb, ite_eq_left ha]
    simp only [reference, mass, CylinderLaw.mass, sourceChild_reduce n y a ha]
    ring
  · have hb : ¬ legal n (reduceResidue (n + 1) y) a :=
      fun hb => ha ((legal_reduce_iff n y a).mpr hb)
    rw [ite_eq_right hb, ite_eq_right ha]
    simp

theorem information_succ_le (p : PMF ℕ+) (n : ℕ) :
    information p (n + 1) ≤ information p n := by
  change relativeEnergy (mass p (n + 2)) (reference p (n + 1)) ≤
    relativeEnergy (mass p (n + 1)) (reference p n)
  rw [mass_succ_push p (n + 1), reference_succ_push p n]
  exact relativeEnergy_push_le (kernel p (n + 1)) (mass p (n + 1))
    (reference p n) (kernel_nonneg p (n + 1)) (kernel_row_mass p (n + 1))
    (reference_nonneg p n) (zero_reference_mass p n)

theorem information_antitone (p : PMF ℕ+) : Antitone (information p) :=
  antitone_nat_of_succ_le (information_succ_le p)

theorem reference_eq_referenceOf (p : PMF ℕ+) (n : ℕ) :
    reference p n = referenceOf n (mass p (n + 1)) := by
  funext u
  unfold reference referenceOf
  rw [coarseMassOf_eq_fiber]
  have hc := CylinderLaw.law_child_real_mass p n (reduceResidue n u)
  change (∑ v : Residue (n + 1),
    if reduceResidue n v = reduceResidue n u then mass p (n + 1) v else 0) =
      mass p n (reduceResidue n u) at hc
  rw [hc]

theorem information_eq_finiteInformationOf (p : PMF ℕ+) (n : ℕ) :
    information p n = finiteInformationOf n (mass p (n + 1)) := by
  change relativeEnergy (mass p (n + 1)) (reference p n) = _
  rw [reference_eq_referenceOf]
  exact (finiteInformationOf_eq_relativeEnergy n (mass p (n + 1))
    (mass_nonneg p (n + 1))).symm

theorem information_le_two (p : PMF ℕ+) (n : ℕ) : information p n ≤ 2 := by
  rw [information_eq_finiteInformationOf]
  exact finiteInformationOf_le_two n (mass p (n + 1)) (mass_nonneg p (n + 1))
    (mass_sum p (n + 1))

theorem information_eq_zero_tail (p : PMF ℕ+) {n r : ℕ}
    (hn : information p n = 0) (hr : n ≤ r) : information p r = 0 := by
  exact le_antisymm ((information_antitone p hr).trans_eq hn) (information_nonneg p r)

theorem information_summable_of_zero (p : PMF ℕ+) (n : ℕ)
    (hn : information p n = 0) : Summable (information p) := by
  apply summable_of_ne_finset_zero (s := Finset.range n)
  intro r hr
  exact information_eq_zero_tail p hn (by simpa only [Finset.mem_range, not_lt] using hr)


end Collatz.TiltedSyracuseLaws.Information
