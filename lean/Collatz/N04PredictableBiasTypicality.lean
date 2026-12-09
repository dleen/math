import Collatz.N04FullTypicalityTransport

/-!
# Actual high-domain predictable bias typicality

The observer is the complete actual killed epoch Cesaro reward. The physical
strip `level ≤ 4L+1` is removed at its actual expected-count Green payment;
all remaining states use the exact full-return observer and its own level's
Haar offset mean. The original signed initial offset is retained.
-/

namespace Collatz.N04PredictableBiasTypicality

noncomputable section

open Set MeasureTheory Filter Function
open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04ClockTypicality
open Collatz.N04ClockControl Collatz.N04EpochOccupation Collatz.N04EpochExtraction
open Collatz.N04ExcursionProcess Collatz.N04EpochRestartLaw Collatz.N04EpochLevelLaw
open Collatz.N04EpochStartup Collatz.N04OccupationFC Collatz.N04LevelGridLimit
open Collatz.N04ActualReturnInvariance Collatz.N04EpochResolvent
open Collatz.N04ActualTypicality Collatz.N04FullTypicalityTransport
open scoped ENNReal BigOperators Topology Classical

local instance predictableMeasurableState : MeasurableSpace State := ⊤
local instance predictableMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance predictableBorelZ2 : BorelSpace Z2 := ⟨rfl⟩
local instance predictableFiniteState (p : State) (v : ℕ) : IsFiniteMeasure (epochStateLaw p v) :=
  ⟨by rw [epochStateLaw_mass]; exact measure_lt_top Collatz.N04ClockMartingale.clockTapeLaw _⟩
local instance predictableFiniteEpoch (p : State) (v : ℕ) : IsFiniteMeasure (epochLaw p v) :=
  ⟨by rw [epochLaw_mass]; exact measure_lt_top Collatz.N04ClockMartingale.clockTapeLaw _⟩
local instance predictableFiniteOccupation (p : State) (m : ℕ) : IsFiniteMeasure (epochOccupation p m) :=
  ⟨(epochOccupation_mass_le p m).trans_lt (by finiteness)⟩
local instance predictableFiniteNormalized (D : ℤ) (m : ℕ) :
    IsFiniteMeasure (normalizedEpochOccupation ⟨1,D⟩ m) := normalizedOccupation_finite D m

/-- The source's ordinary finite strip in the epoch level coordinate. -/
def highChart (L : ℕ) : Set RawState := (lowLevelCells (2*L))ᶜ

theorem measurableSet_lowLevelCells (C : ℕ) : MeasurableSet (lowLevelCells C) :=
  MeasurableSet.iUnion (fun j => MeasurableSet.iUnion
    (fun _ => Collatz.N04EpochExtraction.measurableSet_levelCell j))

theorem measurableSet_highChart (L : ℕ) : MeasurableSet (highChart L) :=
  (measurableSet_lowLevelCells (2*L)).compl

private theorem oddHalfChart_low_preimage (C : ℕ) :
    oddHalfChart ⁻¹' lowLevelCells C = lowLevelCells C := by
  ext z
  simp only [lowLevelCells, Set.mem_preimage, Set.mem_iUnion,
    Collatz.N04EpochExtraction.levelCell, Set.mem_ofPred_eq, oddHalfChart]

/-- Exact normalization of chart strip mass, retaining the zero cap. -/
theorem chart_low_mass_real (D : ℤ) (m C : ℕ) :
    (chartOccupation D m).real (lowLevelCells C) =
      (epochOccupation ⟨1,D⟩ m).real (lowLevelCells C) / epochNormalizer ⟨1,D⟩ m := by
  rw [measureReal_def, chartOccupation,
    Measure.map_apply continuous_oddHalfChart.measurable (measurableSet_lowLevelCells C),
    oddHalfChart_low_preimage, normalizedEpochOccupation, smul_apply, smul_eq_mul,
    ENNReal.toReal_mul, ENNReal.toReal_inv]
  change (epochNormalizer ⟨1,D⟩ m)⁻¹ * _ = _
  rw [measureReal_def]
  ring

/-- Every fixed ordinary strip has vanishing actual normalized occupation. -/
theorem actual_chart_low_mass_limit (D : ℤ) (C : ℕ) :
    Tendsto (fun m => (chartOccupation D m).real (lowLevelCells C)) atTop (𝓝 0) := by
  have hn := all_offset_epochNormalizer_tendsto_atTop D
  have ht : Tendsto (fun m => (2*((C+1 : ℕ) : ℝ)) / epochNormalizer ⟨1,D⟩ m)
      atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn
  apply squeeze_zero' (Eventually.of_forall (fun _ => measureReal_nonneg)) _ ht
  filter_upwards [hn.eventually_gt_atTop 0] with m hm
  rw [chart_low_mass_real]
  apply div_le_div_of_nonneg_right _ hm.le
  have hb := ENNReal.toReal_mono (by finiteness) (epochOccupation_lowLevelCells_le m C D)
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast] using hb

/-- Restrict a bounded measurable observer to the source high-domain. Its
complement is paid by the exact actual strip mass. -/
theorem highChart_integral_error (D : ℤ) (m L : ℕ) (f : RawState → ℝ)
    (hf : Measurable f) (B : ℝ) (_hB : 0 ≤ B) (hb : ∀ z, |f z| ≤ B) :
    |(∫ z, (highChart L).indicator f z ∂chartOccupation D m) -
      ∫ z, f z ∂chartOccupation D m| ≤ B * (chartOccupation D m).real (lowLevelCells (2*L)) := by
  have hi := bounded_integrable (chartOccupation D m) f hf B hb
  have hil := hi.indicator (measurableSet_lowLevelCells (2*L))
  have hih := hi.indicator (measurableSet_highChart L)
  have heq : (highChart L).indicator f = fun z => f z - (lowLevelCells (2*L)).indicator f z := by
    funext z
    by_cases hz : z ∈ lowLevelCells (2*L) <;> simp [highChart, hz]
  rw [heq, integral_sub hi hil, sub_sub_cancel_left, abs_neg]
  calc
    _ ≤ ∫ z, |(lowLevelCells (2*L)).indicator f z| ∂chartOccupation D m := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
        ((lowLevelCells (2*L)).indicator f)
    _ ≤ ∫ z, (lowLevelCells (2*L)).indicator (fun _ : RawState => B) z ∂chartOccupation D m := by
      apply integral_mono (by simpa only [Real.norm_eq_abs] using hil.norm)
        ((integrable_const B).indicator (measurableSet_lowLevelCells (2*L)))
      intro z
      by_cases hz : z ∈ lowLevelCells (2*L)
      · simpa only [Set.indicator_of_mem hz] using hb z
      · simp only [Set.indicator_of_notMem hz, abs_zero]
        exact le_rfl
    _ = B * (chartOccupation D m).real (lowLevelCells (2*L)) := by
      rw [integral_indicator (measurableSet_lowLevelCells (2*L)), setIntegral_const, smul_eq_mul]
      ring

/-- Full TYP on exactly the source domain `J>2L`. -/
theorem actual_high_domain_clock_typicality (D : ℤ) (k L : ℕ) :
    Tendsto (fun m => ∫ z, (highChart L).indicator
      (centeredObserver (chartFullBias k L)) z ∂chartOccupation D m) atTop (𝓝 0) := by
  have ht := actual_full_clock_typicality D k L
  change Tendsto (fun m => ∫ z, centeredObserver (chartFullBias k L) z ∂chartOccupation D m)
    atTop (𝓝 0) at ht
  have hbound := centeredObserver_abs_le (chartFullBias k L) (chartFullBias_measurable k L)
    ((k : ℝ)+1) (by positivity) (chartFullBias_abs_le k L)
  have herr : Tendsto (fun m => (∫ z, (highChart L).indicator
      (centeredObserver (chartFullBias k L)) z ∂chartOccupation D m) -
        ∫ z, centeredObserver (chartFullBias k L) z ∂chartOccupation D m) atTop (𝓝 0) := by
    apply squeeze_zero_norm
    · intro m
      simpa only [Real.norm_eq_abs] using highChart_integral_error D m L
        (centeredObserver (chartFullBias k L))
        (centeredObserver_measurable _ (chartFullBias_measurable k L))
        (2*((k : ℝ)+1)) (by positivity) hbound
    · simpa only [mul_zero] using (actual_chart_low_mass_limit D (2*L)).const_mul
        (2*((k : ℝ)+1))
  have h := herr.add ht
  simpa only [sub_add_cancel, add_zero] using h

/-- The source's Haar-offset envelope, preserving the physical level rather
than a residue or a refreshed offset. -/
def levelHaarEnvelope (k L : ℕ) (J : Z2) : ℝ :=
  ∫ W : Z2, |chartFullBias k L (J,W)| ∂Collatz.ShortcutPair.haar

/-- Exact actual predictable high-domain test. -/
def predictableTypicalityTest (k L : ℕ) (p : State) : ℝ :=
  if 4*L+1 < p.level then
    |epochCesaro (cappedEpochBias k) L p| - levelHaarEnvelope k L (epochIndex p : Z2)
  else 0

/-- The compact and literal source coordinates coincide at every actual
integer epoch, without changing the original signed initial offset. -/
theorem chart_fullBias_integer (k L : ℕ) (p : State) (hp : integerEpoch p) :
    chartFullBias k L (oddHalfChart (epochCoordinate p)) = fullCesaroBias k L (rawEmbed p) := by
  have hD : parityP (p.offset : Z2) = true := by
    rw [parityP_intCast]
    exact parityZ_eq_true ((integerEpoch_iff p).mp hp).2
  have heven : (2 : Z2) ∣ (p.offset : Z2) - 1 := by
    rw [two_dvd_iff_parityHom, map_sub, map_one, (parityP_true_iff _).mp hD, sub_self]
  have hchart : oddChart (oddHalfChart (epochCoordinate p)) = epochCoordinate p := by
    apply Prod.ext
    · rfl
    · change 2 * halfP ((p.offset : Z2)-1) + 1 = (p.offset : Z2)
      rw [two_mul_halfP heven]
      ring
  rw [chartFullBias, hchart, ← rawEmbed_eq_epochEmbed p hp]

private theorem highChart_integer_iff (L : ℕ) (p : State) (hp : integerEpoch p) :
    oddHalfChart (epochCoordinate p) ∈ highChart L ↔ 4*L+1 < p.level := by
  have hlevel : p.level = 2*epochIndex p+1 := by
    have hs := ((integerEpoch_iff p).mp hp).1
    dsimp only [epochIndex]
    omega
  have hmem : oddHalfChart (epochCoordinate p) ∈ lowLevelCells (2*L) ↔ epochIndex p ≤ 2*L := by
    simp only [lowLevelCells, Set.mem_iUnion, Collatz.N04EpochExtraction.levelCell,
      Set.mem_ofPred_eq, oddHalfChart, epochCoordinate]
    unfold epochIndex
    constructor
    · rintro ⟨j,hj,heq⟩
      have he : (p.level - 1) / 2 = j := Nat.cast_injective heq
      rw [he]
      have := Finset.mem_range.mp hj
      omega
    · intro h
      exact ⟨epochIndex p, Finset.mem_range.mpr (by omega), rfl⟩
  simp only [highChart, Set.mem_compl_iff, hmem]
  omega

/-- Pointwise equality on the support of every actual epoch law. -/
theorem predictableTypicalityTest_chart (k L : ℕ) (p : State) (hp : integerEpoch p) :
    predictableTypicalityTest k L p = (highChart L).indicator
      (centeredObserver (chartFullBias k L)) (oddHalfChart (epochCoordinate p)) := by
  by_cases hs : 4*L+1 < p.level
  · have hm := (highChart_integer_iff L p hp).mpr hs
    rw [predictableTypicalityTest, ite_eq_left hs, Set.indicator_of_mem hm, centeredObserver,
      chart_fullBias_integer k L p hp, epochCesaro_cappedBias_full k L p hp hs]
    rfl
  · have hm := (highChart_integer_iff L p hp).not.mpr hs
    rw [predictableTypicalityTest, ite_eq_right hs, Set.indicator_of_notMem hm]

/-- Measure-facing adapter for any bounded measurable actual chart test. -/
theorem actual_chart_statePayment (D : ℤ) (m : ℕ) (f : RawState → ℝ)
    (hf : Measurable f) (B : ℝ) (hb : ∀ z, |f z| ≤ B) :
    (∫ z, f z ∂chartOccupation D m) =
      statePayment ⟨1,D⟩ m (f ∘ oddHalfChart ∘ epochCoordinate) / epochNormalizer ⟨1,D⟩ m := by
  rw [chartOccupation, integral_map_of_stronglyMeasurable continuous_oddHalfChart.measurable
    hf.stronglyMeasurable, normalizedEpochOccupation, integral_smul_measure, ENNReal.toReal_inv]
  have heq : (∫ z, f (oddHalfChart z) ∂epochOccupation ⟨1,D⟩ m) =
      statePayment ⟨1,D⟩ m (f ∘ oddHalfChart ∘ epochCoordinate) := by
    rw [epochOccupation, integral_finsetSum_measure]
    · unfold statePayment
      apply Finset.sum_congr rfl
      intro v _
      rw [← map_epochCoordinate_epochStateLaw]
      exact integral_map_of_stronglyMeasurable (measurable_from_top (f := epochCoordinate))
        (hf.comp continuous_oddHalfChart.measurable).stronglyMeasurable
    · intro v _
      apply Integrable.of_bound ((hf.comp continuous_oddHalfChart.measurable).aestronglyMeasurable) B
      exact Eventually.of_forall (fun z => by
        simpa only [Real.norm_eq_abs, Function.comp_def] using hb (oddHalfChart z))
  rw [heq, smul_eq_mul]
  change (epochNormalizer ⟨1,D⟩ m)⁻¹ * _ = _
  ring

/-- Actual expected-state-payment TYP for the complete killed epoch Cesaro
observer on physical `level>4L+1`, from initial state `(1,D)`. -/
theorem actual_predictable_statePayment_typicality (D : ℤ) (k L : ℕ) :
    Tendsto (fun m => statePayment ⟨1,D⟩ m (predictableTypicalityTest k L) /
      epochNormalizer ⟨1,D⟩ m) atTop (𝓝 0) := by
  let f := (highChart L).indicator (centeredObserver (chartFullBias k L))
  have hf : Measurable f := (centeredObserver_measurable _ (chartFullBias_measurable k L)).indicator
    (measurableSet_highChart L)
  have hb (z : RawState) : |f z| ≤ 2*((k : ℝ)+1) := by
    by_cases hz : z ∈ highChart L
    · simpa only [f, Set.indicator_of_mem hz] using centeredObserver_abs_le _
        (chartFullBias_measurable k L) _ (by positivity) (chartFullBias_abs_le k L) z
    · simp only [f, Set.indicator_of_notMem hz, abs_zero]; positivity
  have heq (m : ℕ) : (∫ z, f z ∂chartOccupation D m) =
      statePayment ⟨1,D⟩ m (predictableTypicalityTest k L) / epochNormalizer ⟨1,D⟩ m := by
    rw [actual_chart_statePayment D m f hf (2*((k : ℝ)+1)) hb]
    congr 1
    unfold statePayment
    apply Finset.sum_congr rfl
    intro v _
    apply integral_congr_ae
    filter_upwards [epochStateLaw_ae_epoch ⟨1,D⟩ v] with p hp
    exact (predictableTypicalityTest_chart k L p hp).symm
  have ht : Tendsto (fun m => ∫ z, f z ∂chartOccupation D m) atTop (𝓝 0) :=
    actual_high_domain_clock_typicality D k L
  simpa only [heq] using ht

end
end Collatz.N04PredictableBiasTypicality
