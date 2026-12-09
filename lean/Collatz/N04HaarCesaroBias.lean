import Collatz.N04ClockTypicality
import Collatz.N04HaarCharts
import Collatz.N04HighBitTranslation

/-!
# Literal Haar centering of the capped N04 reward

This supplies the exact capped holding Haar mean one and the capped
pre-direction Haar-odd mean zero, at the actual raw rows. The later Cesaro
decay requires the source's stopping-coset replica argument; it is not
assumed here as an unnamed bound supplier.
-/

namespace Collatz.N04HaarCesaroBias

noncomputable section

open Set MeasureTheory Filter
open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04ClockTypicality
open scoped BigOperators ENNReal Classical

local instance haarCesaroMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance haarCesaroBorelZ2 : BorelSpace Z2 := ⟨rfl⟩

def divisibilityReward (e : ℕ) (D : Z2) : ℝ := if dyadicResidue e D = 0 then 1 else 0

theorem continuous_divisibilityReward (e : ℕ) : Continuous (divisibilityReward e) :=
  (continuous_of_discreteTopology : Continuous (fun a : ZMod (2 ^ e) => if a = 0 then (1 : ℝ) else 0)).comp
    (continuous_toZModPow e)

theorem integrable_divisibilityReward (e : ℕ) : Integrable (divisibilityReward e) haar :=
  (continuous_divisibilityReward e).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integral_divisibilityReward (e : ℕ) :
    (∫ D, divisibilityReward e D ∂haar) = ((2 : ℝ) ^ e)⁻¹ := by
  have heq : divisibilityReward e = (cylinder e 0).indicator (fun _ => (1 : ℝ)) := by
    funext D
    by_cases hd : dyadicResidue e D = 0 <;>
      simp [divisibilityReward, Collatz.ShortcutPair.cylinder, hd]
  rw [heq, integral_indicator (measurable_cylinder e 0), setIntegral_const,
    measureReal_def, haar_cylinder]
  simp

def capMean (e : ℕ) (D : Z2) : ℝ := (cappedValuation e D : ℝ) + divisibilityReward e D

theorem cappedValuation_cast_sum (e : ℕ) (D : Z2) :
    (cappedValuation e D : ℝ) = ∑ i ∈ Finset.range e, divisibilityReward (i + 1) D := by
  simp only [cappedValuation, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero,
    divisibilityReward]

theorem continuous_capMean (e : ℕ) : Continuous (capMean e) := by
  have hv : Continuous (fun D => (cappedValuation e D : ℝ)) := by
    simp only [cappedValuation_cast_sum]
    exact continuous_finsetSum _ (fun i _ => continuous_divisibilityReward (i + 1))
  exact hv.add (continuous_divisibilityReward e)

def geometricMass (e : ℕ) : ℝ :=
  (∑ i ∈ Finset.range e, ((2 : ℝ) ^ (i + 1))⁻¹) + ((2 : ℝ) ^ e)⁻¹

theorem geometricMass_eq_one (e : ℕ) : geometricMass e = 1 := by
  induction e with
  | zero => simp [geometricMass]
  | succ e ih =>
    have hsplit : ((2 : ℝ) ^ (e + 1))⁻¹ + ((2 : ℝ) ^ (e + 1))⁻¹ = ((2 : ℝ) ^ e)⁻¹ := by
      rw [pow_succ, mul_inv_rev]
      norm_num
      ring
    have heq : geometricMass (e + 1) = geometricMass e := by
      unfold geometricMass
      rw [Finset.sum_range_succ]
      linarith
    exact heq.trans ih

/-- Exact Haar mean for every cap, including zero as a virtual cap. -/
theorem integral_capMean (e : ℕ) : (∫ D, capMean e D ∂haar) = 1 := by
  have hv : Integrable (fun D => (cappedValuation e D : ℝ)) haar := by
    have hc : Continuous (fun D => (cappedValuation e D : ℝ)) := by
      simp only [cappedValuation_cast_sum]
      exact continuous_finsetSum _ (fun i _ => continuous_divisibilityReward (i + 1))
    exact hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold capMean
  rw [integral_add hv (integrable_divisibilityReward e)]
  simp only [cappedValuation_cast_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_divisibilityReward (i + 1)),
    integral_divisibilityReward]
  simp only [integral_divisibilityReward]
  exact geometricMass_eq_one e

theorem residue_zero_refine {e : ℕ} {D : Z2}
    (h : dyadicResidue (e + 1) D = 0) : dyadicResidue e D = 0 := by
  have hd : (2 : Z2) ^ (e + 1) ∣ D := by
    simpa only [map_zero, sub_zero] using (dyadicResidue_eq_iff_dvd (e + 1) D 0).mp
      (by simpa only [map_zero] using h)
  have hsmall : dyadicResidue e D = dyadicResidue e 0 := dyadicResidue_eq_of_dvd e
    (by simpa only [sub_zero] using (pow_dvd_pow (2 : Z2) (by omega : e ≤ e + 1)).trans hd)
  simpa only [map_zero, sub_zero] using hsmall

theorem cappedValuation_of_zero_residue (e : ℕ) (D : Z2) (h : dyadicResidue e D = 0) :
    cappedValuation e D = e := by
  have hd : (2 : Z2) ^ e ∣ D := by
    simpa only [map_zero, sub_zero] using (dyadicResidue_eq_iff_dvd e D 0).mp
      (by simpa only [map_zero] using h)
  have hzero (i : ℕ) (hi : i ∈ Finset.range e) : dyadicResidue (i + 1) D = 0 := by
    have hsmall : dyadicResidue (i + 1) D = dyadicResidue (i + 1) 0 :=
      dyadicResidue_eq_of_dvd (i + 1) (by
        simpa only [sub_zero] using
          (pow_dvd_pow (2 : Z2) (by have := Finset.mem_range.mp hi; omega)).trans hd)
    simpa only [map_zero, sub_zero] using hsmall
  unfold cappedValuation
  have heq : (∑ i ∈ Finset.range e, if dyadicResidue (i + 1) D = 0 then 1 else 0) =
      ∑ _i ∈ Finset.range e, 1 := by
    exact Finset.sum_congr rfl (fun i hi => by rw [ite_eq_left (hzero i hi)])
  rw [heq]
  simp

/-- Exact square change under a one-digit cap extension. -/
theorem capMean_square_increment (e : ℕ) (D : Z2) :
    capMean (e + 1) D ^ 2 = capMean e D ^ 2 -
      (2 * (e : ℝ) + 1) * divisibilityReward e D +
        (4 * (e : ℝ) + 4) * divisibilityReward (e + 1) D := by
  have hv : cappedValuation (e + 1) D = cappedValuation e D +
      (if dyadicResidue (e + 1) D = 0 then 1 else 0) := Finset.sum_range_succ _ e
  by_cases he : dyadicResidue e D = 0
  · have hcap := cappedValuation_of_zero_residue e D he
    by_cases hn : dyadicResidue (e + 1) D = 0 <;>
      simp only [capMean, divisibilityReward, hv, he, hn, ite_true, ite_false, hcap,
        Nat.cast_add, Nat.cast_one, Nat.cast_zero] <;> ring
  · have hn : dyadicResidue (e + 1) D ≠ 0 := fun hn => he (residue_zero_refine hn)
    simp only [capMean, divisibilityReward, hv, he, hn, ite_false,
      add_zero, mul_zero, sub_zero]

theorem integral_capMean_square (e : ℕ) :
    (∫ D, capMean e D ^ 2 ∂haar) = 3 - 2 * ((2 : ℝ) ^ e)⁻¹ := by
  induction e with
  | zero =>
    have hz (D : Z2) : dyadicResidue 0 D = 0 := Subsingleton.elim (α := ZMod 1) _ _
    norm_num [capMean, cappedValuation, divisibilityReward, hz]
  | succ e ih =>
    have hi : Integrable (fun D => capMean e D ^ 2) haar :=
      ((continuous_capMean e).pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have h0 := (integrable_divisibilityReward e).const_mul (2 * (e : ℝ) + 1)
    have h1 := (integrable_divisibilityReward (e + 1)).const_mul (4 * (e : ℝ) + 4)
    simp_rw [capMean_square_increment e]
    have hsubI : Integrable (fun D => capMean e D ^ 2 - (2 * (e : ℝ) + 1) * divisibilityReward e D) haar :=
      hi.sub h0
    rw [integral_add hsubI h1, integral_sub hi h0,
      integral_const_mul, integral_const_mul, integral_divisibilityReward,
      integral_divisibilityReward, ih]
    rw [pow_succ, mul_inv_rev]
    norm_num
    ring

theorem integral_capMean_square_le_three (e : ℕ) : (∫ D, capMean e D ^ 2 ∂haar) ≤ 3 := by
  rw [integral_capMean_square]
  have h : 0 ≤ ((2 : ℝ) ^ e)⁻¹ := by positivity
  linarith

theorem cappedHoldingMean_eq_capMean (k : ℕ) (s D : Z2) :
    cappedHoldingMean k (s, D) = capMean (cappedValuation k (threePow s - 1)) D := rfl

theorem integral_cappedHoldingMean (k : ℕ) (s : Z2) :
    (∫ D, cappedHoldingMean k (s, D) ∂haar) = 1 := by
  simp only [cappedHoldingMean_eq_capMean]
  exact integral_capMean _

theorem continuous_cappedHoldingMean_offset (k : ℕ) (s : Z2) :
    Continuous (fun D => cappedHoldingMean k (s, D)) := by
  simp only [cappedHoldingMean_eq_capMean]
  exact continuous_capMean _

theorem integral_cappedHoldingMean_affine (k : ℕ) (s : Z2) (u : Z2ˣ) (a : Z2) :
    (∫ D, cappedHoldingMean k (s, (u : Z2) * D + a) ∂haar) = 1 := by
  have hm : Measurable (fun D : Z2 => (u : Z2) * D + a) := by fun_prop
  rw [← integral_map_of_stronglyMeasurable hm
    (continuous_cappedHoldingMean_offset k s).stronglyMeasurable,
    (measurePreserving_unit_affine u a).map_eq]
  exact integral_cappedHoldingMean k s

theorem integral_cappedHoldingMean_square_affine_le_three (k : ℕ) (s : Z2) (u : Z2ˣ) (a : Z2) :
    (∫ D, cappedHoldingMean k (s, (u : Z2) * D + a) ^ 2 ∂haar) ≤ 3 := by
  have hm : Measurable (fun D : Z2 => (u : Z2) * D + a) := by fun_prop
  let f : Z2 → ℝ := fun D => cappedHoldingMean k (s, D) ^ 2
  have hf : StronglyMeasurable f := by
    exact ((continuous_cappedHoldingMean_offset k s).pow 2).stronglyMeasurable
  change (∫ D, f ((u : Z2) * D + a) ∂haar) ≤ 3
  rw [← integral_map_of_stronglyMeasurable hm
    hf,
    (measurePreserving_unit_affine u a).map_eq]
  dsimp only [f]
  simp only [cappedHoldingMean_eq_capMean]
  exact integral_capMean_square_le_three _

/-- Exact source capped predictable excess has Haar-odd mean zero. This
uses both actual affine landing maps from the same initial odd-offset chart. -/
theorem integral_cappedBias_odd_chart (k : ℕ) (s : Z2) :
    (∫ x, cappedBias k (s, 2 * x + 1) ∂haar) = 0 := by
  have hi0 : Integrable (fun x : Z2 => cappedHoldingMean k (s + 1, 3 * x + 2)) haar :=
    ((continuous_cappedHoldingMean_offset k (s + 1)).comp (by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hi1 : Integrable (fun x : Z2 => cappedHoldingMean k (s - 1, x + shear (s - 1))) haar :=
    ((continuous_cappedHoldingMean_offset k (s - 1)).comp (by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have heq : (fun x : Z2 => cappedBias k (s, 2 * x + 1)) = fun x =>
      (cappedHoldingMean k (s + 1, 3 * x + 2) +
        cappedHoldingMean k (s - 1, x + shear (s - 1))) / 2 - 1 := by
    funext x
    rw [cappedBias, raw0_odd_chart, raw1_odd_chart]
  have h0 := integral_cappedHoldingMean_affine k (s + 1) threeUnit 2
  have h1 := integral_cappedHoldingMean_affine k (s - 1) 1 (shear (s - 1))
  simp only [coe_threeUnit, Units.val_one, one_mul] at h0 h1
  rw [heq]
  have hsub := integral_sub ((hi0.add hi1).div_const 2) (integrable_const (1 : ℝ))
  change (∫ x, (cappedHoldingMean k (s + 1, 3 * x + 2) +
    cappedHoldingMean k (s - 1, x + shear (s - 1))) / 2 - 1 ∂haar) = _ at hsub
  rw [hsub]
  simp only [Pi.add_apply]
  rw [integral_div]
  have hadd := integral_add hi0 hi1
  change (∫ x, cappedHoldingMean k (s + 1, 3 * x + 2) +
    cappedHoldingMean k (s - 1, x + shear (s - 1)) ∂haar) = _ at hadd
  rw [hadd, h0, h1]
  simp

theorem integral_cappedBias_even_chart (k : ℕ) (s : Z2) :
    (∫ x, cappedBias k (s, 2 * x) ∂haar) = 0 := by
  have hi0 : Integrable (fun x : Z2 => cappedHoldingMean k (s, x)) haar :=
    (continuous_cappedHoldingMean_offset k s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi1 : Integrable (fun x : Z2 => cappedHoldingMean k (s, 3 * x + shear s)) haar :=
    ((continuous_cappedHoldingMean_offset k s).comp (by fun_prop)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have heq : (fun x : Z2 => cappedBias k (s, 2 * x)) = fun x =>
      (cappedHoldingMean k (s, x) + cappedHoldingMean k (s, 3 * x + shear s)) / 2 - 1 := by
    funext x
    rw [cappedBias, raw0_even_chart, raw1_even_chart]
  have h0 := integral_cappedHoldingMean k s
  have h1 := integral_cappedHoldingMean_affine k s threeUnit (shear s)
  simp only [coe_threeUnit] at h1
  rw [heq]
  have hsub := integral_sub ((hi0.add hi1).div_const 2) (integrable_const (1 : ℝ))
  change (∫ x, (cappedHoldingMean k (s, x) +
    cappedHoldingMean k (s, 3 * x + shear s)) / 2 - 1 ∂haar) = _ at hsub
  rw [hsub]
  simp only [Pi.add_apply]
  rw [integral_div]
  have hadd := integral_add hi0 hi1
  change (∫ x, cappedHoldingMean k (s, x) +
    cappedHoldingMean k (s, 3 * x + shear s) ∂haar) = _ at hadd
  rw [hadd, h0, h1]
  simp

theorem integral_parity_split {f : Z2 → ℝ} (hf : Continuous f) :
    (∫ D, f D ∂haar) = ((∫ x, f (2 * x) ∂haar) + (∫ x, f (2 * x + 1) ∂haar)) / 2 := by
  have hi0 : Integrable f (parityChartMeasure 0) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi1 : Integrable f (parityChartMeasure 1) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  conv_lhs => rw [← parityHaarMixture_eq_haar]
  rw [parityHaarMixture,
    integral_add_measure (hi0.smul_measure (by norm_num)) (hi1.smul_measure (by norm_num)),
    integral_smul_measure, integral_smul_measure]
  have hm0 : Measurable (fun x : Z2 => 2 * x + 0) := by fun_prop
  have hm1 : Measurable (fun x : Z2 => 2 * x + 1) := by fun_prop
  simp only [parityChartMeasure]
  rw [integral_map_of_stronglyMeasurable hm0 hf.stronglyMeasurable,
    integral_map_of_stronglyMeasurable hm1 hf.stronglyMeasurable]
  simp only [add_zero, ENNReal.toReal_inv, ENNReal.toReal_ofNat, smul_eq_mul]
  ring

def scanContinuation (k H ell : ℕ) (z : RawState) : ℝ :=
  if isEpoch z then finiteEpochReward (cappedBias k) H (ell - 1) z
    else finiteEpochReward (cappedBias k) H ell z

theorem continuous_scanContinuation (k H ell : ℕ) : Continuous (scanContinuation k H ell) := by
  have hp : RealJointPrecision (H + (k + 1)) (scanContinuation k H ell) := by
    intro z z' h
    have hE := isEpoch_congr (by omega : 1 ≤ H + (k + 1)) h
    have h0 := finiteEpochReward_precision (by omega : 1 ≤ k + 1)
      (cappedBias_precision k) H (ell - 1) z z' h
    have h1 := finiteEpochReward_precision (by omega : 1 ≤ k + 1)
      (cappedBias_precision k) H ell z z' h
    simp only [scanContinuation, hE, h0, h1]
  exact hp.continuous

theorem integral_affine_eq {f : Z2 → ℝ} (hf : Continuous f) (u : Z2ˣ) (a : Z2) :
    (∫ x, f ((u : Z2) * x + a) ∂haar) = ∫ D, f D ∂haar := by
  have hm : Measurable (fun x : Z2 => (u : Z2) * x + a) := by fun_prop
  rw [← integral_map_of_stronglyMeasurable hm hf.stronglyMeasurable,
    (measurePreserving_unit_affine u a).map_eq]

/-- Every finite physical truncation has the exact annealed zero mean,
separately in the initial even and odd charts. Terminal epoch selection is
made by the literal raw rows and is never conditioned on future survival. -/
theorem finiteEpochReward_Haar_chart_zero (k H ell : ℕ) (s : Z2) :
    (∫ x, finiteEpochReward (cappedBias k) H ell (s, 2 * x) ∂haar) = 0 ∧
      (∫ x, finiteEpochReward (cappedBias k) H ell (s, 2 * x + 1) ∂haar) = 0 := by
  induction H generalizing ell s with
  | zero =>
    by_cases he : ell = 0
    · subst ell
      simp only [finiteEpochReward, ite_true]
      exact ⟨integral_cappedBias_even_chart k s, integral_cappedBias_odd_chart k s⟩
    · simp [finiteEpochReward, he]
  | succ H ih =>
    by_cases he : ell = 0
    · subst ell
      simp only [finiteEpochReward_zero_lag]
      exact ⟨integral_cappedBias_even_chart k s, integral_cappedBias_odd_chart k s⟩
    · have hzero (t : Z2) : (∫ D, scanContinuation k H ell (t, D) ∂haar) = 0 := by
        have hc : Continuous (fun D : Z2 => scanContinuation k H ell (t, D)) :=
          (continuous_scanContinuation k H ell).comp (continuous_const.prodMk continuous_id)
        rw [integral_parity_split hc]
        have h0 : (∫ x, scanContinuation k H ell (t, 2 * x) ∂haar) = 0 := by
          have hE (x : Z2) : ¬isEpoch (t, 2 * x) := by simp [isEpoch, parityP_two_mul]
          simpa only [scanContinuation, hE, ite_false] using (ih ell t).1
        have h1 : (∫ x, scanContinuation k H ell (t, 2 * x + 1) ∂haar) = 0 := by
          cases ht : parityP t
          · have hE (x : Z2) : ¬isEpoch (t, 2 * x + 1) := by simp [isEpoch, ht]
            simpa only [scanContinuation, hE, ite_false] using (ih ell t).2
          · have hE (x : Z2) : isEpoch (t, 2 * x + 1) := ⟨ht, parityP_two_mul_add_one x⟩
            simpa only [scanContinuation, hE, ite_true] using (ih (ell - 1) t).2
        rw [h0, h1]
        norm_num
      have hc (t : Z2) : Continuous (fun D : Z2 => scanContinuation k H ell (t, D)) :=
        (continuous_scanContinuation k H ell).comp (continuous_const.prodMk continuous_id)
      have ha (t : Z2) (u : Z2ˣ) (a : Z2) :
          (∫ x, scanContinuation k H ell (t, (u : Z2) * x + a) ∂haar) = 0 :=
        (integral_affine_eq (hc t) u a).trans (hzero t)
      have hrec (z : RawState) : finiteEpochReward (cappedBias k) (H + 1) ell z =
          (scanContinuation k H ell (raw0 z) + scanContinuation k H ell (raw1 z)) / 2 := by
        simp only [finiteEpochReward, he, ite_false, scanContinuation]
      constructor
      · have hi0 : Integrable (fun x : Z2 => scanContinuation k H ell (s, x)) haar :=
          (hc s).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hi1 : Integrable (fun x : Z2 => scanContinuation k H ell (s, 3 * x + shear s)) haar :=
          ((hc s).comp (by fun_prop)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        simp only [hrec, raw0_even_chart, raw1_even_chart]
        rw [integral_div, integral_add hi0 hi1, hzero s]
        have h1 := ha s threeUnit (shear s)
        simp only [coe_threeUnit] at h1
        rw [h1]
        norm_num
      · have hi0 : Integrable (fun x : Z2 => scanContinuation k H ell (s + 1, 3 * x + 2)) haar :=
          ((hc (s + 1)).comp (by fun_prop)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        have hi1 : Integrable (fun x : Z2 => scanContinuation k H ell (s - 1, x + shear (s - 1))) haar :=
          ((hc (s - 1)).comp (by fun_prop)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
        simp only [hrec, raw0_odd_chart, raw1_odd_chart]
        rw [integral_div, integral_add hi0 hi1]
        have h0 := ha (s + 1) threeUnit 2
        have h1 := ha (s - 1) 1 (shear (s - 1))
        simp only [coe_threeUnit, Units.val_one, one_mul] at h0 h1
        rw [h0, h1]
        norm_num

theorem truncatedCesaroBias_Haar_odd_mean_zero (k L H : ℕ) (s : Z2) :
    (∫ x, truncatedCesaroBias k L H (s, 2 * x + 1) ∂haar) = 0 := by
  have hi (i : ℕ) : Integrable
      (fun x : Z2 => finiteEpochReward (cappedBias k) H (L + i) (s, 2 * x + 1)) haar :=
    ((finiteEpochReward_precision (by omega : 1 ≤ k + 1) (cappedBias_precision k) H (L + i)).continuous.comp
      (by fun_prop)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  unfold truncatedCesaroBias
  rw [integral_div, integral_finsetSum _ (fun i _ => hi i)]
  simp only [(finiteEpochReward_Haar_chart_zero k H _ s).2, Finset.sum_const_zero, zero_div]

/-- The actual initial capped bias has a cap-independent Haar second moment.
This is a one-epoch input to the replica argument, not its Cesaro decay. -/
theorem integral_cappedBias_odd_chart_square_le_two (k : ℕ) (s : Z2) :
    (∫ x, cappedBias k (s, 2 * x + 1) ^ 2 ∂haar) ≤ 2 := by
  let a : Z2 → ℝ := fun x => cappedHoldingMean k (s + 1, 3 * x + 2)
  let b : Z2 → ℝ := fun x => cappedHoldingMean k (s - 1, x + shear (s - 1))
  have ha : Continuous a := (continuous_cappedHoldingMean_offset k (s + 1)).comp (by fun_prop)
  have hb : Continuous b := (continuous_cappedHoldingMean_offset k (s - 1)).comp (by fun_prop)
  have hia : Integrable a haar := ha.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hib : Integrable b haar := hb.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hia2 : Integrable (fun x => a x ^ 2) haar :=
    (ha.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hib2 : Integrable (fun x => b x ^ 2) haar :=
    (hb.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let G : Z2 → ℝ := fun x => (a x ^ 2 + b x ^ 2) / 2 - a x - b x + 1
  have hiG : Integrable G haar := (((hia2.add hib2).div_const 2).sub hia).sub hib |>.add (integrable_const 1)
  have hp : Continuous (fun x : Z2 => cappedBias k (s, 2 * x + 1) ^ 2) :=
    ((cappedBias_precision k).continuous.comp (by fun_prop)).pow 2
  have hip : Integrable (fun x : Z2 => cappedBias k (s, 2 * x + 1) ^ 2) haar :=
    hp.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hpoint (x : Z2) : cappedBias k (s, 2 * x + 1) ^ 2 ≤ G x := by
    have heq : cappedBias k (s, 2 * x + 1) = (a x + b x) / 2 - 1 := by
      rw [cappedBias, raw0_odd_chart, raw1_odd_chart]
    rw [heq]
    dsimp only [G]
    nlinarith [sq_nonneg (a x - b x)]
  have hI := integral_mono_ae hip hiG (Eventually.of_forall hpoint)
  have hGI : (∫ x, G x ∂haar) =
      ((∫ x, a x ^ 2 ∂haar) + (∫ x, b x ^ 2 ∂haar)) / 2 -
        (∫ x, a x ∂haar) - (∫ x, b x ∂haar) + 1 := by
    dsimp only [G]
    have h1 : Integrable (fun x => a x ^ 2 + b x ^ 2) haar := hia2.add hib2
    have h2 : Integrable (fun x => (a x ^ 2 + b x ^ 2) / 2) haar := h1.div_const 2
    have h3 : Integrable (fun x => (a x ^ 2 + b x ^ 2) / 2 - a x) haar := h2.sub hia
    have h4 : Integrable (fun x => (a x ^ 2 + b x ^ 2) / 2 - a x - b x) haar := h3.sub hib
    rw [integral_add h4 (integrable_const (1 : ℝ)),
      integral_sub h3 hib, integral_sub h2 hia,
      integral_div, integral_add hia2 hib2]
    simp
  rw [hGI] at hI
  have hA := integral_cappedHoldingMean_affine k (s + 1) threeUnit 2
  have hB := integral_cappedHoldingMean_affine k (s - 1) 1 (shear (s - 1))
  have hA2 := integral_cappedHoldingMean_square_affine_le_three k (s + 1) threeUnit 2
  have hB2 := integral_cappedHoldingMean_square_affine_le_three k (s - 1) 1 (shear (s - 1))
  simp only [coe_threeUnit, Units.val_one, one_mul] at hA hB hA2 hB2
  change (∫ x, a x ∂haar) = 1 at hA
  change (∫ x, b x ∂haar) = 1 at hB
  change (∫ x, a x ^ 2 ∂haar) ≤ 3 at hA2
  change (∫ x, b x ^ 2 ∂haar) ≤ 3 at hB2
  rw [hA, hB] at hI
  linarith

/-- The actual branch multiplier is a unit for every selected parity and bit. -/
def rawMultiplierUnit (p b : Bool) : Z2ˣ := if p.xor b then threeUnit else 1

theorem coe_rawMultiplierUnit (p b : Bool) :
    (rawMultiplierUnit p b : Z2) = rawMultiplier p b := by
  cases p <;> cases b <;> simp [rawMultiplierUnit, rawMultiplier, coe_threeUnit]

/-- A single step flushes one prescribed offset digit, with its literal unit
multiplier and the same level for every unread tail in that input coset. -/
theorem rawStep_coset_affine (b : Bool) (q : ℕ) (s c x : Z2) :
    rawStep b (s, c + (2 : Z2) ^ (q + 1) * x) =
      ((rawStep b (s, c)).1,
        (rawStep b (s, c)).2 + (2 : Z2) ^ q * rawMultiplier (parityP c) b * x) := by
  have hd : c + (2 : Z2) ^ (q + 1) * x - c = (2 : Z2) ^ (q + 1) * x := by ring
  have ht := rawStep_dyadic_transport b q s 0 c
    (c + (2 : Z2) ^ (q + 1) * x) ⟨x, hd⟩ (by simp)
  have hs := rawStep_scaled_offset_difference b q s 0 c
    (c + (2 : Z2) ^ (q + 1) * x) x 0 hd (by simp)
  simp only [add_zero, mul_zero, ite_self, sub_zero] at hs ht
  apply Prod.ext
  · exact ht.1
  · linear_combination hs

/-- The exact unread-tail law through an arbitrary fixed literal word.
The multiplier is one unit shared by all tail values; no refreshed offset or
finite Markov quotient is introduced. `q` digits remain after the word. -/
theorem rawWord_coset_affine (w : List Bool) (q : ℕ) (s c : Z2) :
    ∃ u : Z2ˣ, ∀ x : Z2,
      rawWord w (s, c + (2 : Z2) ^ (w.length + q) * x) =
        ((rawWord w (s, c)).1,
          (rawWord w (s, c)).2 + (2 : Z2) ^ q * (u : Z2) * x) := by
  induction w generalizing s c with
  | nil =>
    refine ⟨1, ?_⟩
    intro x
    simp [rawWord]
  | cons b w ih =>
    let z := rawStep b (s, c)
    obtain ⟨u, hu⟩ := ih z.1 z.2
    refine ⟨u * rawMultiplierUnit (parityP c) b, ?_⟩
    intro x
    have he : (b :: w).length + q = w.length + q + 1 := by simp; omega
    simp only [rawWord, he]
    rw [rawStep_coset_affine]
    have harg : (2 : Z2) ^ (w.length + q) * rawMultiplier (parityP c) b * x =
        (2 : Z2) ^ (w.length + q) * (rawMultiplier (parityP c) b * x) := by ring
    rw [harg]
    have h := hu (rawMultiplier (parityP c) b * x)
    change rawWord w (z.1, z.2 + (2 : Z2) ^ (w.length + q) *
      (rawMultiplier (parityP c) b * x)) = _
    rw [h]
    apply Prod.ext
    · rfl
    · simp only [Units.val_mul, coe_rawMultiplierUnit]
      ring

/-- After all prescribed digits have been flushed, the actual fixed-word
endpoint offset is Haar. This is the deterministic-word primitive for the
joint stopping-coset argument, rather than that stopping argument itself. -/
theorem rawWord_flushed_offset_measurePreserving (w : List Bool) (s c : Z2) :
    MeasurePreserving (fun x : Z2 =>
      (rawWord w (s, c + (2 : Z2) ^ w.length * x)).2) haar haar := by
  obtain ⟨u, hu⟩ := rawWord_coset_affine w 0 s c
  have heq : (fun x : Z2 => (rawWord w (s, c + (2 : Z2) ^ w.length * x)).2) =
      (fun x => (u : Z2) * x + (rawWord w (s, c)).2) := by
    funext x
    have h := congrArg Prod.snd (hu x)
    simpa only [Nat.add_zero, pow_zero, one_mul, add_comm] using h
  rw [heq]
  exact measurePreserving_unit_affine u _

theorem finiteEpochReward_Haar_zero (k H ell : ℕ) (s : Z2) :
    (∫ D, finiteEpochReward (cappedBias k) H ell (s, D) ∂haar) = 0 := by
  have hc : Continuous (fun D : Z2 => finiteEpochReward (cappedBias k) H ell (s, D)) :=
    ((finiteEpochReward_precision (by omega : 1 ≤ k + 1)
      (cappedBias_precision k) H ell).continuous).comp (continuous_const.prodMk continuous_id)
  rw [integral_parity_split hc, (finiteEpochReward_Haar_chart_zero k H ell s).1,
    (finiteEpochReward_Haar_chart_zero k H ell s).2]
  norm_num

/-- The endpoint section test can be exposed after the prescribed digits
are flushed. Each actual output parity class is centered separately, even
when the requested lag is decremented at that same endpoint. -/
theorem scanContinuation_Haar_zero (k H ell : ℕ) (s : Z2) :
    (∫ D, scanContinuation k H ell (s, D) ∂haar) = 0 := by
  have hc : Continuous (fun D : Z2 => scanContinuation k H ell (s, D)) :=
    (continuous_scanContinuation k H ell).comp (continuous_const.prodMk continuous_id)
  rw [integral_parity_split hc]
  have h0 : (∫ x, scanContinuation k H ell (s, 2 * x) ∂haar) = 0 := by
    have hE (x : Z2) : ¬isEpoch (s, 2 * x) := by simp [isEpoch, parityP_two_mul]
    simpa only [scanContinuation, hE, ite_false] using
      (finiteEpochReward_Haar_chart_zero k H ell s).1
  have h1 : (∫ x, scanContinuation k H ell (s, 2 * x + 1) ∂haar) = 0 := by
    cases hs : parityP s
    · have hE (x : Z2) : ¬isEpoch (s, 2 * x + 1) := by simp [isEpoch, hs]
      simpa only [scanContinuation, hE, ite_false] using
        (finiteEpochReward_Haar_chart_zero k H ell s).2
    · have hE (x : Z2) : isEpoch (s, 2 * x + 1) :=
        ⟨hs, parityP_two_mul_add_one x⟩
      simpa only [scanContinuation, hE, ite_true] using
        (finiteEpochReward_Haar_chart_zero k H (ell - 1) s).2
  rw [h0, h1]
  norm_num

/-- Exact centering after a deterministic coset flush, allowing an arbitrary
remaining physical horizon and target lag in the actual scanner recursion. -/
theorem finiteEpochReward_flushed_coset_zero (w : List Bool) (s c : Z2) (k H ell : ℕ) :
    (∫ x, finiteEpochReward (cappedBias k) H ell
      (rawWord w (s, c + (2 : Z2) ^ w.length * x)) ∂haar) = 0 := by
  obtain ⟨u, hu⟩ := rawWord_coset_affine w 0 s c
  have heq (x : Z2) : rawWord w (s, c + (2 : Z2) ^ w.length * x) =
      ((rawWord w (s, c)).1, (u : Z2) * x + (rawWord w (s, c)).2) := by
    simpa only [Nat.add_zero, pow_zero, one_mul, add_comm] using hu x
  simp only [heq]
  have hc : Continuous (fun D : Z2 => finiteEpochReward (cappedBias k) H ell
      ((rawWord w (s, c)).1, D)) :=
    ((finiteEpochReward_precision (by omega : 1 ≤ k + 1)
      (cappedBias_precision k) H ell).continuous).comp (continuous_const.prodMk continuous_id)
  exact (integral_affine_eq hc u _).trans (finiteEpochReward_Haar_zero k H ell _)

/-- Fixed-word coset cancellation with the actual endpoint epoch test.
This is the primitive needed when a later replica reaches its target exactly
at the final digit-flushing step; the earlier reward and stopping event still
need their separate joint prefix/coset-law adapter. -/
theorem scanContinuation_flushed_coset_zero (w : List Bool) (s c : Z2) (k H ell : ℕ) :
    (∫ x, scanContinuation k H ell
      (rawWord w (s, c + (2 : Z2) ^ w.length * x)) ∂haar) = 0 := by
  obtain ⟨u, hu⟩ := rawWord_coset_affine w 0 s c
  have heq (x : Z2) : rawWord w (s, c + (2 : Z2) ^ w.length * x) =
      ((rawWord w (s, c)).1, (u : Z2) * x + (rawWord w (s, c)).2) := by
    simpa only [Nat.add_zero, pow_zero, one_mul, add_comm] using hu x
  simp only [heq]
  have hc : Continuous (fun D : Z2 => scanContinuation k H ell
      ((rawWord w (s, c)).1, D)) :=
    (continuous_scanContinuation k H ell).comp (continuous_const.prodMk continuous_id)
  exact (integral_affine_eq hc u _).trans (scanContinuation_Haar_zero k H ell _)

end
end Collatz.N04HaarCesaroBias
