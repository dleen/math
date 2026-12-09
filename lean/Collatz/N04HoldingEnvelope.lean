import Collatz.N04HoldingMean
import Mathlib.MeasureTheory.Group.LIntegral

/-!
# A dyadic Haar envelope for the literal holding mean

The envelope retains its infinite value at level zero. Its doubled Haar
integral is finite, and pays the actual first positive epoch return uniformly
over offset laws. Return invariance is a separate premise for exact mean four.
-/

namespace Collatz.N04HoldingMean

noncomputable section

open Set MeasureTheory Collatz.ShortcutPair Collatz.N04RawCompact
open Collatz.N04EpochOccupation
open scoped ENNReal BigOperators
open scoped Classical

local instance envelopeMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance envelopeBorelZ2 : BorelSpace Z2 := ⟨rfl⟩

theorem mem_cylinder_zero_iff_dvd (n : ℕ) (s : Z2) :
    s ∈ cylinder n 0 ↔ (2 : Z2) ^ n ∣ s := by
  change dyadicResidue n s = 0 ↔ _
  simpa only [map_zero, sub_zero] using dyadicResidue_eq_iff_dvd n s 0

def divIndicator (n : ℕ) (s : Z2) : ℝ≥0∞ :=
  (cylinder (n + 1) 0).indicator (fun _ => 1) s

theorem divIndicator_eq_if (n : ℕ) (s : Z2) :
    divIndicator n s = if (2 : Z2) ^ (n + 1) ∣ s then 1 else 0 := by
  simp only [divIndicator, Set.indicator, mem_cylinder_zero_iff_dvd]

theorem measurable_divIndicator (n : ℕ) : Measurable (divIndicator n) :=
  measurable_const.indicator (measurable_cylinder (n + 1) 0)

def levelEnvelope (s : Z2) : ℝ≥0∞ := 3 + ∑' n : ℕ, divIndicator n s

theorem measurable_levelEnvelope : Measurable levelEnvelope :=
  measurable_const.add (Measurable.tsum (fun n => measurable_divIndicator n))

theorem holdingMean_le_levelEnvelope (s D : Z2) :
    holdingMean (s, D) ≤ levelEnvelope s := by
  classical
  by_cases hex : ∃ r : ℕ, ¬(2 : Z2) ^ (r + 1) ∣ s
  · let r := Nat.find hex
    have hg : ¬(2 : Z2) ^ (r + 1) ∣ s := Nat.find_spec hex
    have hcost : holdingMean (s, D) ≤ 3 + (r : ℝ≥0∞) := by
      have h := holdingMean_compact_guard_le (r + 1) s D hg
      have heq : ((r + 1 : ℕ) : ℝ≥0∞) + 2 = 3 + (r : ℝ≥0∞) := by
        simp only [Nat.cast_add, Nat.cast_one]
        ring
      rw [heq] at h
      exact h
    have hsum : (∑ n ∈ Finset.range r, divIndicator n s) = (r : ℝ≥0∞) := by
      have hterm : ∀ n ∈ Finset.range r, divIndicator n s = 1 := by
        intro n hn
        have hdiv : (2 : Z2) ^ (n + 1) ∣ s := by
          by_contra hbad
          exact Nat.find_min hex (Finset.mem_range.mp hn) hbad
        rw [divIndicator_eq_if, ite_eq_left hdiv]
      rw [Finset.sum_congr rfl hterm]
      simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
    have hle := sum_le_tsum (f := fun n => divIndicator n s) (Finset.range r)
    rw [hsum] at hle
    exact hcost.trans (add_le_add le_rfl hle)
  · have hterm : ∀ n, divIndicator n s = 1 := by
      intro n
      rw [divIndicator_eq_if]
      exact ite_eq_left (by by_contra hn; exact hex ⟨n, hn⟩)
    have htop : levelEnvelope s = ∞ := by
      rw [levelEnvelope]
      simp only [hterm, ENNReal.tsum_const_eq_top_of_ne_zero (by norm_num : (1 : ℝ≥0∞) ≠ 0),
        add_top]
    rw [htop]
    exact le_top

theorem twoPow_dvd_double_iff (n : ℕ) (s : Z2) :
    (2 : Z2) ^ (n + 1) ∣ 2 * s ↔ (2 : Z2) ^ n ∣ s := by
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    apply mul_left_cancel₀ (by norm_num : (2 : Z2) ≠ 0)
    simpa only [pow_succ', mul_assoc] using hk
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    rw [hk, pow_succ', mul_assoc]

theorem divIndicator_double (n : ℕ) (s : Z2) :
    divIndicator n (2 * s) = (cylinder n 0).indicator (fun _ => 1) s := by
  rw [divIndicator_eq_if]
  simp only [Set.indicator, mem_cylinder_zero_iff_dvd, twoPow_dvd_double_iff]

theorem lintegral_divIndicator_double (n : ℕ) :
    (∫⁻ s, divIndicator n (2 * s) ∂haar) = ((2 : ℝ≥0∞) ^ n)⁻¹ := by
  simp_rw [divIndicator_double]
  rw [lintegral_indicator_const (measurable_cylinder n 0), one_mul, haar_cylinder]

theorem lintegral_levelEnvelope_double :
    (∫⁻ s, levelEnvelope (2 * s) ∂haar) = 5 := by
  have hm : Measurable (fun s : Z2 => 2 * s) := by fun_prop
  simp only [levelEnvelope]
  rw [lintegral_add_left measurable_const, lintegral_const,
    lintegral_tsum (f := fun n (s : Z2) => divIndicator n (2 * s))
      (fun n => ((measurable_divIndicator n).comp hm).aemeasurable)]
  simp_rw [lintegral_divIndicator_double, ENNReal.inv_pow]
  rw [ENNReal.tsum_geometric_two, measure_univ, mul_one]
  norm_num

theorem lintegral_levelEnvelope_shifted_double (a : Z2) :
    (∫⁻ s, levelEnvelope (2 * (s + a)) ∂haar) = 5 := by
  rw [lintegral_add_right_eq_self (fun s : Z2 => levelEnvelope (2 * s)) a]
  exact lintegral_levelEnvelope_double

theorem levelEnvelope_oddChart_mean :
    (∫⁻ s, ((2 : ℝ≥0∞)⁻¹ * levelEnvelope (s + 1) +
      (2 : ℝ≥0∞)⁻¹ * levelEnvelope (s - 1)) ∂parityChartMeasure 1) = 5 := by
  have hp : Measurable (fun s : Z2 => levelEnvelope (s + 1)) :=
    measurable_levelEnvelope.comp (by fun_prop)
  have hm : Measurable (fun s : Z2 => levelEnvelope (s - 1)) :=
    measurable_levelEnvelope.comp (by fun_prop)
  have hc : Measurable (fun s : Z2 => 2 * s + 1) := by fun_prop
  have hf : Measurable (fun s : Z2 => (2 : ℝ≥0∞)⁻¹ * levelEnvelope (s + 1) +
      (2 : ℝ≥0∞)⁻¹ * levelEnvelope (s - 1)) :=
    (measurable_const.mul hp).add (measurable_const.mul hm)
  rw [parityChartMeasure, lintegral_map hf hc]
  have heq : (fun s : Z2 => levelEnvelope (2 * s + 1 + 1)) =
      (fun s : Z2 => levelEnvelope (2 * (s + 1))) := by
    funext s
    congr 1
    ring
  have heq' : (fun s : Z2 => levelEnvelope (2 * s + 1 - 1)) =
      (fun s : Z2 => levelEnvelope (2 * s)) := by
    funext s
    congr 1
    ring
  have hpRaw : Measurable (fun s : Z2 => levelEnvelope (2 * s + 1 + 1)) := hp.comp hc
  have hmRaw : Measurable (fun s : Z2 => levelEnvelope (2 * s + 1 - 1)) := hm.comp hc
  have hfirst : Measurable (fun s : Z2 => (2 : ℝ≥0∞)⁻¹ *
      levelEnvelope (2 * s + 1 + 1)) := measurable_const.mul hpRaw
  rw [lintegral_add_left hfirst,
    lintegral_const_mul _ hpRaw,
    lintegral_const_mul _ hmRaw,
    heq, heq', lintegral_levelEnvelope_shifted_double, lintegral_levelEnvelope_double]
  rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]

theorem first_step_holding_budget_le_eight (η : Measure RawState) [IsProbabilityMeasure η]
    (hsection : η.restrict epochSection = η) (hlevel : η.fst = parityChartMeasure 1) :
    (∫⁻ z, epochPotential holdingMean z ∂alive η 1) ≤ 8 := by
  have h := first_step_budget_le_level_envelope η hsection holdingMean
    measurable_holdingMean holdingMean_of_odd levelEnvelope
    (fun z => holdingMean_le_levelEnvelope z.1 z.2)
  have hm : Measurable (fun s : Z2 => (2 : ℝ≥0∞)⁻¹ * levelEnvelope (s + 1) +
      (2 : ℝ≥0∞)⁻¹ * levelEnvelope (s - 1)) := by
    exact (measurable_const.mul (measurable_levelEnvelope.comp (by fun_prop))).add
      (measurable_const.mul (measurable_levelEnvelope.comp (by fun_prop)))
  have he : (∫⁻ z : RawState, (2 : ℝ≥0∞)⁻¹ * levelEnvelope (z.1 + 1) +
      (2 : ℝ≥0∞)⁻¹ * levelEnvelope (z.1 - 1) ∂η) = 5 := by
    rw [← lintegral_map hm measurable_fst]
    change (∫⁻ s, (2 : ℝ≥0∞)⁻¹ * levelEnvelope (s + 1) +
      (2 : ℝ≥0∞)⁻¹ * levelEnvelope (s - 1) ∂η.fst) = 5
    rw [hlevel, levelEnvelope_oddChart_mean]
  simpa only [measure_univ, mul_one, he, show (3 : ℝ≥0∞) + 5 = 8 by norm_num] using h

theorem literal_epoch_occupationMass_le_nine (η : Measure RawState) [IsProbabilityMeasure η]
    (hsection : η.restrict epochSection = η) (hlevel : η.fst = parityChartMeasure 1) :
    occupationMass η ≤ 9 :=
  occupationMass_le_nine_of_budget η (epochPotential holdingMean)
    (measurable_epochPotential holdingMean measurable_holdingMean) holdingMean_epoch_unitDrift
    (first_step_holding_budget_le_eight η hsection hlevel)

end
end Collatz.N04HoldingMean
