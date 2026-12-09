import Collatz.FlagshipActualOrdinaryFirstClock
import Collatz.ShortcutPairHaarLaw

/-!
# Deterministic-endpoint concentration for the actual ordinary Haar clock

The actual odd-prefix statistic has unconditional Haar variance n/4 through
the exact finite residue/word bijection. Endpoint comparison uses the finite
first-clock dictionary only almost everywhere. No independence conditional
on the balanced stopping time or infinite-clock identity is asserted.
The survival events remain the original literal ordinary and shortcut events.
-/

namespace Collatz.FlagshipActualHaarTail
noncomputable section
open Set MeasureTheory Filter Function
open Collatz.ShortcutPair
open scoped Topology Classical ENNReal BigOperators

local instance endpointMeasurableZ2 : MeasurableSpace (PadicInt 2) := borel (PadicInt 2)
local instance endpointBorelZ2 : BorelSpace (PadicInt 2) := ⟨rfl⟩

def haarWordOddCount : List Bool → ℕ
  | [] => 0
  | b :: w => (if b then 1 else 0) + haarWordOddCount w

/-- At absorption, labels are the actual single-orbit shortcut parities. -/
theorem oddCountP_eq_absorbed_labels (n : ℕ) (x : PadicInt 2) :
    oddCountP n x = haarWordOddCount (actualLabelsP n absorbed x) := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [oddCountP, actualLabelsP, haarWordOddCount, nextBaseP, oddBitP, ih]

def residueOddCount (n : ℕ) (r : ZMod (2 ^ n)) : ℕ :=
  haarWordOddCount (residueLabels n absorbed r).val

theorem oddCountP_eq_residueOddCount (n : ℕ) (x : PadicInt 2) :
    oddCountP n x = residueOddCount n (PadicInt.toZModPow n x) := by
  rw [oddCountP_eq_absorbed_labels, actualLabelsP_eq_residue]
  rfl

/-- Doubled centered count has squared mass n*2^n, without an IID premise. -/
theorem haarWordOddCount_centered_square_sum (n : ℕ) :
    (∑ w : List.Vector Bool n, (2 * (haarWordOddCount w.val : ℝ) - (n : ℝ)) ^ 2) =
      (n : ℝ) * (2 : ℝ) ^ n := by
  induction n with
  | zero =>
      have hz : ∀ w : List.Vector Bool 0, haarWordOddCount w.val = 0 := by
        intro w
        rw [List.eq_nil_of_length_eq_zero w.property]
        rfl
      simp [hz]
  | succ n ih =>
      rw [← (wordConsEquiv n).sum_comp (fun w : List.Vector Bool (n + 1) =>
        (2 * (haarWordOddCount w.val : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2),
        Fintype.sum_prod_type, Fintype.sum_bool]
      simp only [wordConsEquiv_val]
      calc
        (∑ w : List.Vector Bool n,
          (2 * (haarWordOddCount (true :: w.val) : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2) +
          (∑ w : List.Vector Bool n,
            (2 * (haarWordOddCount (false :: w.val) : ℝ) - ((n + 1 : ℕ) : ℝ)) ^ 2) =
            ∑ w : List.Vector Bool n,
              (2 * (2 * (haarWordOddCount w.val : ℝ) - (n : ℝ)) ^ 2 + 2) := by
          rw [← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro w _
          simp [haarWordOddCount]
          ring
        _ = 2 * (∑ w : List.Vector Bool n,
            (2 * (haarWordOddCount w.val : ℝ) - (n : ℝ)) ^ 2) + 2 * (2 : ℝ) ^ n := by
          simp [Finset.sum_add_distrib, ← Finset.mul_sum, mul_comm]
        _ = ((n + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (n + 1) := by
          rw [ih, pow_succ]
          push_cast
          ring

theorem residueOddCount_centered_square_sum (n : ℕ) :
    (∑ r : ZMod (2 ^ n), (2 * (residueOddCount n r : ℝ) - (n : ℝ)) ^ 2) =
      (n : ℝ) * (2 : ℝ) ^ n := by
  have h := sum_residueLabels n absorbed
    (fun w : List.Vector Bool n =>
      (2 * (haarWordOddCount w.val : ℝ) - (n : ℝ)) ^ 2)
  exact h.trans (haarWordOddCount_centered_square_sum n)

def oddCountDeviation (δ : ℝ) (n : ℕ) : Set (PadicInt 2) :=
  {x | δ * (n : ℝ) < |(oddCountP n x : ℝ) - (n : ℝ) / 2|}

def oddCountDeviationResidues (δ : ℝ) (n : ℕ) : Finset (ZMod (2 ^ n)) :=
  Finset.univ.filter fun r => δ * (n : ℝ) < |(residueOddCount n r : ℝ) - (n : ℝ) / 2|

theorem oddCountDeviation_eq_cylinder_union (δ : ℝ) (n : ℕ) :
    oddCountDeviation δ n = ⋃ r ∈ oddCountDeviationResidues δ n, cylinder n r := by
  ext x
  simp only [oddCountDeviation, Set.mem_ofPred_eq, Set.mem_iUnion,
    oddCountDeviationResidues, Finset.mem_filter, Finset.mem_univ, true_and,
    Collatz.ShortcutPair.cylinder, Set.mem_preimage, Set.mem_singleton_iff]
  rw [oddCountP_eq_residueOddCount]
  constructor
  · intro hx
    exact ⟨_, hx, rfl⟩
  · rintro ⟨r, hr, hxr⟩
    simpa only [hxr] using hr

theorem measurableSet_oddCountDeviation (δ : ℝ) (n : ℕ) :
    MeasurableSet (oddCountDeviation δ n) := by
  rw [oddCountDeviation_eq_cylinder_union]
  exact Finset.measurableSet_biUnion _ (fun r _ => measurable_cylinder n r)

theorem haar_oddCountDeviation_eq_residue_fraction (δ : ℝ) (n : ℕ) :
    haar.real (oddCountDeviation δ n) =
      ((oddCountDeviationResidues δ n).card : ℝ) / (2 : ℝ) ^ n := by
  change (haar (oddCountDeviation δ n)).toReal = _
  rw [oddCountDeviation_eq_cylinder_union, haar_cylinder_union]
  simp

/-- Unconditional actual Haar Chebyshev, only at deterministic prefix n. -/
theorem haar_oddCountDeviation_le {δ : ℝ} (hδ : 0 < δ) {n : ℕ} (hn : 0 < n) :
    haar.real (oddCountDeviation δ n) ≤ 1 / (4 * δ ^ 2 * (n : ℝ)) := by
  let R := oddCountDeviationResidues δ n
  have hnreal : 0 < (n : ℝ) := by exact_mod_cast hn
  have hcell : ∀ r ∈ R, 4 * δ ^ 2 * (n : ℝ) ^ 2 ≤
      (2 * (residueOddCount n r : ℝ) - (n : ℝ)) ^ 2 := by
    intro r hr
    have hrlarge : δ * (n : ℝ) < |(residueOddCount n r : ℝ) - (n : ℝ) / 2| :=
      (Finset.mem_filter.mp hr).2
    have habs : |2 * (residueOddCount n r : ℝ) - (n : ℝ)| =
        2 * |(residueOddCount n r : ℝ) - (n : ℝ) / 2| := by
      rw [show 2 * (residueOddCount n r : ℝ) - (n : ℝ) =
        2 * ((residueOddCount n r : ℝ) - (n : ℝ) / 2) by ring, abs_mul]
      norm_num
    have hlarge : 2 * δ * (n : ℝ) < |2 * (residueOddCount n r : ℝ) - (n : ℝ)| := by
      rw [habs]
      linarith
    have hlow : 0 ≤ 2 * δ * (n : ℝ) := by positivity
    have hproduct := mul_nonneg (sub_nonneg.mpr hlarge.le)
      (add_nonneg (abs_nonneg (2 * (residueOddCount n r : ℝ) - (n : ℝ))) hlow)
    nlinarith [sq_abs (2 * (residueOddCount n r : ℝ) - (n : ℝ))]
  have hmass : (R.card : ℝ) * (4 * δ ^ 2 * (n : ℝ) ^ 2) ≤ (n : ℝ) * (2 : ℝ) ^ n := by
    calc
      (R.card : ℝ) * (4 * δ ^ 2 * (n : ℝ) ^ 2) = ∑ r ∈ R, 4 * δ ^ 2 * (n : ℝ) ^ 2 := by
        simp [mul_comm]
      _ ≤ ∑ r ∈ R, (2 * (residueOddCount n r : ℝ) - (n : ℝ)) ^ 2 := Finset.sum_le_sum hcell
      _ ≤ ∑ r : ZMod (2 ^ n), (2 * (residueOddCount n r : ℝ) - (n : ℝ)) ^ 2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ R) (fun r _ _ => sq_nonneg _)
      _ = (n : ℝ) * (2 : ℝ) ^ n := residueOddCount_centered_square_sum n
  have hmass' : (R.card : ℝ) * (4 * δ ^ 2 * (n : ℝ)) ≤ (2 : ℝ) ^ n := by
    have hscaled : (n : ℝ) * ((R.card : ℝ) * (4 * δ ^ 2 * (n : ℝ))) ≤ (n : ℝ) * (2 : ℝ) ^ n := by
      convert hmass using 1; ring
    exact le_of_mul_le_mul_left hscaled hnreal
  rw [haar_oddCountDeviation_eq_residue_fraction]
  change (R.card : ℝ) / (2 : ℝ) ^ n ≤ _
  apply (div_le_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ n)
    (by positivity : 0 < 4 * δ ^ 2 * (n : ℝ))).mpr
  simpa only [one_mul] using hmass'

/-- Finite actual U dictionary, with the original real survival deadline. -/
theorem actualOrdinarySurvival_iff_of_actualU_eq {x : PadicInt 2} {u : ℕ}
    (hu : actualU x = (u : WithTop ℕ)) (t : ℝ) :
    x ∈ actualOrdinarySurvival t ↔ t < (u : ℝ) := by
  constructor
  · intro hx
    by_contra h
    have hut : (u : ℝ) ≤ t := le_of_not_gt h
    have hhit : ordinaryAt x u := (actualU_le_iff x u).mp hu.le
    exact hx ⟨u, hut, hhit⟩
  · intro hut
    rintro ⟨v, hvt, hhit⟩
    have hle : actualU x ≤ (v : WithTop ℕ) := (actualU_le_iff x v).mpr hhit
    rw [hu] at hle
    have huv : u ≤ v := WithTop.coe_le_coe.mp hle
    have huvreal : (u : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
    exact (not_lt_of_ge (huvreal.trans hvt)) hut

theorem actualSurvival_nat_iff_of_actualA_eq {x : PadicInt 2} {a : ℕ}
    (ha : actualA x = (a : WithTop ℕ)) (n : ℕ) :
    x ∈ actualSurvival (n : ℝ) ↔ n < a := by
  simpa [ha] using (mem_actualSurvival_iff_actualA (Nat.cast_nonneg n) x)

theorem completedGrid_real (x : PadicInt 2) {n : ℕ} (hn : 0 < n) :
    ((n + oddCountP n x - 1 : ℕ) : ℝ) = (n : ℝ) + (oddCountP n x : ℝ) - 1 := by
  have hnat : n + oddCountP n x - 1 + 1 = n + oddCountP n x := Nat.sub_add_cancel (by omega)
  have hreal : ((n + oddCountP n x - 1 : ℕ) : ℝ) + 1 = (n : ℝ) + (oddCountP n x : ℝ) := by
    exact_mod_cast hnat
  linarith

/-- Upper comparison uses a single deterministic endpoint and AE finite A. -/
theorem actualOrdinarySurvival_endpoint_upper_ae {δ t : ℝ} {n : ℕ} (hn : 0 < n)
    (hdeadline : (3 / 2 + δ) * (n : ℝ) - 1 ≤ t) :
    ∀ᵐ x : PadicInt 2 ∂haar, x ∈ actualOrdinarySurvival t →
      x ∈ actualSurvival (n : ℝ) ∨ x ∈ oddCountDeviation δ n := by
  filter_upwards [actualU_first_balanced_clock_ae] with x hx
  obtain ⟨a, hapos, ha, hu⟩ := hx
  intro hsurv
  by_cases hbad : x ∈ oddCountDeviation δ n
  · exact Or.inr hbad
  · left
    by_contra hnot
    have han : a ≤ n := by
      by_contra h
      exact hnot ((actualSurvival_nat_iff_of_actualA_eq ha n).mpr (by omega))
    have hoc : oddCountP a x ≤ oddCountP n x := oddCountP_monotone x han
    have hgrid : a + oddCountP a x - 1 ≤ n + oddCountP n x - 1 := by omega
    have hgridreal : ((a + oddCountP a x - 1 : ℕ) : ℝ) ≤
        ((n + oddCountP n x - 1 : ℕ) : ℝ) := by exact_mod_cast hgrid
    have habs : |(oddCountP n x : ℝ) - (n : ℝ) / 2| ≤ δ * (n : ℝ) := le_of_not_gt hbad
    have hupper : ((n + oddCountP n x - 1 : ℕ) : ℝ) ≤ t := by
      rw [completedGrid_real x hn]
      have hc := (abs_le.mp habs).2
      linarith
    have hut := (actualOrdinarySurvival_iff_of_actualU_eq hu t).mp hsurv
    exact (not_lt_of_ge (hgridreal.trans hupper)) hut

theorem actualOrdinarySurvival_endpoint_lower_ae {δ t : ℝ} {n : ℕ} (hn : 0 < n)
    (hdeadline : t ≤ (3 / 2 - δ) * (n : ℝ) - 1) :
    ∀ᵐ x : PadicInt 2 ∂haar, x ∈ actualSurvival (n : ℝ) →
      x ∈ actualOrdinarySurvival t ∨ x ∈ oddCountDeviation δ n := by
  filter_upwards [actualU_first_balanced_clock_ae] with x hx
  obtain ⟨a, hapos, ha, hu⟩ := hx
  intro hsurv
  by_cases hbad : x ∈ oddCountDeviation δ n
  · exact Or.inr hbad
  · left
    have hna : n < a := (actualSurvival_nat_iff_of_actualA_eq ha n).mp hsurv
    have hoc : oddCountP n x ≤ oddCountP a x := oddCountP_monotone x hna.le
    have hgrid : n + oddCountP n x - 1 < a + oddCountP a x - 1 := by omega
    have hgridreal : ((n + oddCountP n x - 1 : ℕ) : ℝ) <
        ((a + oddCountP a x - 1 : ℕ) : ℝ) := by exact_mod_cast hgrid
    have habs : |(oddCountP n x : ℝ) - (n : ℝ) / 2| ≤ δ * (n : ℝ) := le_of_not_gt hbad
    have hlower : t ≤ ((n + oddCountP n x - 1 : ℕ) : ℝ) := by
      rw [completedGrid_real x hn]
      have hc := (abs_le.mp habs).1
      linarith
    exact (actualOrdinarySurvival_iff_of_actualU_eq hu t).mpr (hlower.trans_lt hgridreal)

theorem haar_real_le_union_of_ae {E F B : Set (PadicInt 2)}
    (hcover : ∀ᵐ x : PadicInt 2 ∂haar, x ∈ E → x ∈ F ∨ x ∈ B) :
    haar.real E ≤ haar.real F + haar.real B := by
  have hsub : E ≤ᵐ[haar] (F ∪ B : Set (PadicInt 2)) := hcover
  have hmeasure : haar E ≤ haar F + haar B := (measure_mono_ae hsub).trans (measure_union_le F B)
  have hfinite : haar F + haar B ≠ ⊤ :=
    ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩
  have hreal := ENNReal.toReal_mono hfinite hmeasure
  change (haar E).toReal ≤ (haar F).toReal + (haar B).toReal
  simpa only [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] using hreal

theorem actualOrdinarySurvival_probability_endpoint_upper {δ t : ℝ} {n : ℕ}
    (hδ : 0 < δ) (hn : 0 < n) (hdeadline : (3 / 2 + δ) * (n : ℝ) - 1 ≤ t) :
    haar.real (actualOrdinarySurvival t) ≤ haar.real (actualSurvival (n : ℝ)) +
      1 / (4 * δ ^ 2 * (n : ℝ)) := by
  exact (haar_real_le_union_of_ae (actualOrdinarySurvival_endpoint_upper_ae hn hdeadline)).trans
    (add_le_add le_rfl (haar_oddCountDeviation_le hδ hn))

theorem actualOrdinarySurvival_probability_endpoint_lower {δ t : ℝ} {n : ℕ}
    (hδ : 0 < δ) (hn : 0 < n) (hdeadline : t ≤ (3 / 2 - δ) * (n : ℝ) - 1) :
    haar.real (actualSurvival (n : ℝ)) ≤ haar.real (actualOrdinarySurvival t) +
      1 / (4 * δ ^ 2 * (n : ℝ)) := by
  exact (haar_real_le_union_of_ae (actualOrdinarySurvival_endpoint_lower_ae hn hdeadline)).trans
    (add_le_add le_rfl (haar_oddCountDeviation_le hδ hn))

end
end Collatz.FlagshipActualHaarTail
