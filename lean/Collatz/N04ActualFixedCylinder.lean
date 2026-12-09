import Collatz.N04ActualReturnInvariance
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! Identification and fixed-cylinder convergence of actual expected epoch
occupation. All limit Haar/support/return inputs are actual conclusions. -/

namespace Collatz.N04ActualFixedCylinder

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter Function
open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04ClockMartingale Collatz.N04ClockControl
open Collatz.N04ExcursionProcess Collatz.N04EpochOccupation Collatz.N04EpochStartup
open Collatz.N04LevelGridLimit Collatz.N04OccupationLimitStationarity Collatz.N04ActualReturnInvariance
open scoped ENNReal BigOperators Topology Classical

local instance fcMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance fcBorelZ2 : BorelSpace Z2 := ⟨rfl⟩
local instance fcFiniteNormalized (D : ℤ) (m : ℕ) :
    IsFiniteMeasure (normalizedEpochOccupation ⟨1, D⟩ m) := normalizedOccupation_finite D m

def epochHaar : Measure RawState := haar.prod (parityChartMeasure 1)

instance epochHaar_probability : IsProbabilityMeasure epochHaar := by unfold epochHaar; infer_instance

theorem parityChart_odd_restrict (a : Z2) (ha : parityP a = true) :
    (parityChartMeasure a).restrict {x : Z2 | parityP x = true} = parityChartMeasure a := by
  apply Measure.restrict_eq_self_of_ae_mem
  apply (ae_map_iff (by fun_prop : Measurable (fun x : Z2 => 2 * x + a)).aemeasurable
    (clopen_parityP true).isClosed.measurableSet).mpr
  exact Eventually.of_forall (fun x => by
    apply (parityP_true_iff _).mpr
    have heven := (parityP_false_iff (2 * x)).mp (parityP_two_mul x)
    rw [map_add, heven, (parityP_true_iff a).mp ha]
    norm_num)

theorem oddHaar_restrict :
    haar.restrict {x : Z2 | parityP x = true} = (2 : ℝ≥0∞)⁻¹ • parityChartMeasure 1 := by
  have h0 : (parityChartMeasure 0).restrict {x : Z2 | parityP x = true} = 0 := by
    apply Measure.restrict_eq_zero.mpr
    rw [parityChartMeasure, Measure.map_apply (by fun_prop)
      (clopen_parityP true).isClosed.measurableSet]
    have heq : (fun x : Z2 => 2 * x + 0) ⁻¹' {x : Z2 | parityP x = true} = ∅ := by
      ext x
      simp only [add_zero, parityP_two_mul, Bool.false_eq_true, Set.mem_preimage,
        Set.mem_ofPred_eq, Set.mem_empty_iff_false]
    rw [heq, measure_empty]
  rw [← parityHaarMixture_eq_haar, parityHaarMixture, Measure.restrict_add,
    Measure.restrict_smul, Measure.restrict_smul, h0,
    parityChart_odd_restrict 1 (by
      simpa only [mul_zero, zero_add] using parityP_two_mul_add_one (0 : Z2)),
    smul_zero, zero_add]

theorem epochHaar_raw_section : epochRawLaw epochHaar = (4 : ℝ≥0∞) • rawHaar.restrict epochSection := by
  have hm : Measurable (fun J : Z2 => 2 * J + 1) := by fun_prop
  have hmap : epochRawLaw epochHaar = (parityChartMeasure 1).prod (parityChartMeasure 1) := by
    rw [epochRawLaw, epochHaar, parityChartMeasure]
    have h := Measure.map_prod_map haar (parityChartMeasure 1) hm measurable_id
    rw [Measure.map_id] at h
    exact h.symm
  rw [hmap]
  have heq : epochSection = {s : Z2 | parityP s = true} ×ˢ {d : Z2 | parityP d = true} := rfl
  rw [heq, rawHaar, ← Measure.prod_restrict, oddHaar_restrict,
    Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, smul_smul]
  have h2 : (2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ = 1 :=
    ENNReal.mul_inv_cancel (by norm_num) (by norm_num)
  have h4 : (4 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ = 1 := by
    calc
      _ = ((2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹) *
        ((2 : ℝ≥0∞) * (2 : ℝ≥0∞)⁻¹) := by ring
      _ = 1 := by rw [h2]; simp
  rw [h4, one_smul]

theorem epochEmbed_measurableEmbedding : MeasurableEmbedding epochEmbed := by
  apply (continuous_epochEmbed.isClosedEmbedding ?_).measurableEmbedding
  intro z w h
  apply Prod.ext
  · have hl := congrArg Prod.fst h
    change 2 * z.1 + 1 = 2 * w.1 + 1 at hl
    exact mul_left_cancel₀ (by norm_num : (2 : Z2) ≠ 0) (add_right_cancel hl)
  · have hs : (epochEmbed z).2 = (epochEmbed w).2 :=
      congrArg (fun p : RawState => p.2) h
    exact hs

/-- Every actual occupation weak limit is the same joint epoch Haar law. -/
theorem actual_weak_limit_eq_epochHaar (D : ℤ) (s : ℕ → ℕ) (ν : Measure RawState)
    [IsFiniteMeasure ν] (hw : WeakOccupationLimit D s ν) : ν = epochHaar := by
  let := actual_weak_limit_probability D s ν hw
  have hJ := actual_weak_limit_fst_haar D s ν hw
  have hodd := actual_weak_limit_oddOffsets D s ν hw
  have hinv := actual_weak_limit_literal_return_invariant D s ν hw
  have heq := epochRawLaw_invariant_eq_sectionHaar ν hJ hodd hinv
  apply epochEmbed_measurableEmbedding.map_injective
  exact heq.trans epochHaar_raw_section.symm

def occupationProbability (D : ℤ) (m : ℕ) : ProbabilityMeasure RawState :=
  ⟨normalizedEpochOccupation ⟨1, D⟩ (m + 1), normalizedOccupation_probability D (m + 1) (by omega)⟩

def epochHaarProbability : ProbabilityMeasure RawState := ⟨epochHaar, inferInstance⟩

/-- Compactness upgrades uniqueness of actual subsequential limits to full
weak convergence. No selection or stationarity premise is supplied. -/
theorem actual_probability_tendsto_epochHaar (D : ℤ) :
    Tendsto (occupationProbability D) atTop (𝓝 epochHaarProbability) := by
  apply tendsto_of_subseq_tendsto
  intro ns hns
  obtain ⟨ν, ms, hms, hlim⟩ := CompactSpace.tendsto_subseq (fun i => occupationProbability D (ns i))
  have hs : Tendsto (fun i => ns (ms i) + 1) atTop atTop :=
    (tendsto_add_atTop_nat 1).comp (hns.comp hms.tendsto_atTop)
  have hw : WeakOccupationLimit D (fun i => ns (ms i) + 1) (ν : Measure RawState) := by
    refine ⟨hs, ?_⟩
    intro f hf
    let F : BoundedContinuousFunction RawState ℝ := BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩
    have ht := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hlim) F
    exact ht
  have heq := actual_weak_limit_eq_epochHaar D _ (ν : Measure RawState) hw
  have hν : ν = epochHaarProbability := Subtype.ext heq
  rw [hν] at hlim
  exact ⟨ms, hlim⟩

theorem actual_occupation_continuous_limit (D : ℤ) (f : RawState → ℝ) (hf : Continuous f) :
    Tendsto (fun m => ∫ z, f z ∂normalizedEpochOccupation ⟨1, D⟩ m) atTop
      (𝓝 (∫ z, f z ∂epochHaar)) := by
  have h := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp
    (actual_probability_tendsto_epochHaar D)) (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)
  exact (tendsto_add_atTop_iff_nat 1).mp h

/-- A continuous odd-offset coordinate chart. On the actual odd-offset
support it is the literal half of `D-1`; the other fibres are immaterial. -/
def oddDecode (z : RawState) : RawState := (z.1, (raw0 (0, z.2 - 1)).2)

theorem continuous_oddDecode : Continuous oddDecode := by
  exact continuous_fst.prodMk (continuous_snd.comp
    (continuous_raw0.comp (continuous_const.prodMk (continuous_snd.sub continuous_const))))

theorem oddDecode_oddChart (J x : Z2) : oddDecode (J, 2 * x + 1) = (J, x) := by
  have heq : 2 * x + 1 - 1 = 2 * x := by ring
  simp only [oddDecode, heq, raw0_even_chart]

def oddChartOccupation (D : ℤ) (m : ℕ) : Measure RawState :=
  Measure.map oddDecode (normalizedEpochOccupation ⟨1, D⟩ m)

local instance fcFiniteOddChart (D : ℤ) (m : ℕ) : IsFiniteMeasure (oddChartOccupation D m) :=
  (normalizedEpochOccupation ⟨1, D⟩ m).isFiniteMeasure_map oddDecode

theorem oddDecode_epochHaar : Measure.map oddDecode epochHaar = rawHaar := by
  have hm : Measurable (fun x : Z2 => 2 * x + 1) := by fun_prop
  have hmap := Measure.map_prod_map haar haar measurable_id hm
  rw [Measure.map_id, ← parityChartMeasure] at hmap
  rw [epochHaar, hmap, Measure.map_map continuous_oddDecode.measurable
    (measurable_id.prodMap hm)]
  have heq : oddDecode ∘ Prod.map id (fun x : Z2 => 2 * x + 1) = id := by
    funext z
    exact oddDecode_oddChart z.1 z.2
  rw [heq, Measure.map_id]
  rfl

def jointCell (q : ℕ) (a : ResiduePair q) : Set RawState := jointResidue q ⁻¹' {a}

theorem clopen_jointCell (q : ℕ) (a : ResiduePair q) : IsClopen (jointCell q a) :=
  (show IsClopen ({a} : Set (ResiduePair q)) from
    ⟨isClosed_discrete _, isOpen_discrete _⟩).preimage (continuous_jointResidue q)

theorem continuous_jointCell_indicator (q : ℕ) (a : ResiduePair q) :
    Continuous ((jointCell q a).indicator (fun _ : RawState => (1 : ℝ))) := by
  change Continuous (fun z => if z ∈ jointCell q a then (1 : ℝ) else 0)
  apply Continuous.if _ continuous_const continuous_const
  intro z hz
  change z ∈ frontier (jointCell q a) at hz
  rw [(clopen_jointCell q a).frontier_eq] at hz
  exact False.elim hz

theorem actual_odd_chart_cell_limit (D : ℤ) (q : ℕ) (u w : ZMod (2 ^ q)) :
    Tendsto (fun m => chartCellMass (oddChartOccupation D m) q u w) atTop
      (𝓝 (((2 : ℝ) ^ q)⁻¹ ^ 2)) := by
  let A := jointCell q (u, w)
  have hA : MeasurableSet A := (clopen_jointCell q (u, w)).isClosed.measurableSet
  have hc := (continuous_jointCell_indicator q (u, w)).comp continuous_oddDecode
  have ht := actual_occupation_continuous_limit D
    (fun z => A.indicator (fun _ : RawState => (1 : ℝ)) (oddDecode z)) hc
  have hone (μ : Measure RawState) :
      (∫ z, A.indicator (fun _ : RawState => (1 : ℝ)) z ∂μ) = μ.real A := by
    change (∫ z, A.indicator (1 : RawState → ℝ) z ∂μ) = _
    exact integral_indicator_one hA
  have htest (m : ℕ) : (∫ z, A.indicator (fun _ : RawState => (1 : ℝ)) (oddDecode z)
      ∂normalizedEpochOccupation ⟨1, D⟩ m) = chartCellMass (oddChartOccupation D m) q u w := by
    rw [← integral_map_of_stronglyMeasurable continuous_oddDecode.measurable
      (measurable_const.indicator hA).stronglyMeasurable, hone]
    simp only [chartCellMass, measureReal_def]
    rw [Measure.map_apply (continuous_jointResidue q).measurable
      (measurableSet_singleton (u, w))]
    rfl
  have htarget : (∫ z, A.indicator (fun _ : RawState => (1 : ℝ)) (oddDecode z) ∂epochHaar) =
      (((2 : ℝ) ^ q)⁻¹ ^ 2) := by
    rw [← integral_map_of_stronglyMeasurable continuous_oddDecode.measurable
      (measurable_const.indicator hA).stronglyMeasurable, oddDecode_epochHaar,
      hone, measureReal_def]
    have h := map_jointResidue_singleton q (u, w)
    rw [Measure.map_apply (continuous_jointResidue q).measurable (measurableSet_singleton _)] at h
    change (rawHaar (jointResidue q ⁻¹' {(u, w)})).toReal = _
    rw [h]
    simp
  simp_rw [htest] at ht
  rw [htarget] at ht
  exact ht

/-- Source-facing FC on every fixed odd chart grid. It compares the joint
law with its own actual level marginal, not a refreshed marginal. -/
theorem actual_fixedCylinderError_limit (D : ℤ) (q : ℕ) :
    Tendsto (fun m => fixedCylinderError (chartCellMass (oddChartOccupation D m) q))
      atTop (𝓝 0) := by
  let N : ℝ := Fintype.card (ZMod (2 ^ q))
  let c : ℝ := ((2 : ℝ) ^ q)⁻¹ ^ 2
  have hN : 0 < N := by
    change (0 : ℝ) < (Fintype.card (ZMod (2 ^ q)) : ℝ)
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (ZMod (2 ^ q)))
  have hm (u : ZMod (2 ^ q)) : Tendsto
      (fun m => levelMass (chartCellMass (oddChartOccupation D m) q) u) atTop (𝓝 (N * c)) := by
    have h := tendsto_finsetSum Finset.univ (fun w _ => actual_odd_chart_cell_limit D q u w)
    simpa only [levelMass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, N, c] using h
  have hz (u w : ZMod (2 ^ q)) : Tendsto (fun m =>
      |chartCellMass (oddChartOccupation D m) q u w -
        levelMass (chartCellMass (oddChartOccupation D m) q) u / N|) atTop (𝓝 0) := by
    have h := ((actual_odd_chart_cell_limit D q u w).sub ((hm u).div_const N)).abs
    have hc : c - N * c / N = 0 := by
      have heq : N * c / N = c := by field_simp [ne_of_gt hN]
      rw [heq, sub_self]
    change Tendsto _ atTop (𝓝 |c - N * c / N|) at h
    rw [hc, abs_zero] at h
    exact h
  have h := tendsto_finsetSum Finset.univ (fun u _ =>
    tendsto_finsetSum Finset.univ (fun w _ => hz u w))
  simpa only [fixedCylinderError, Finset.sum_const_zero, N] using h

end
end Collatz.N04ActualFixedCylinder
