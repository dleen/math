import Collatz.N04LevelGridLimit
import Collatz.N04ActualEpochDefect
import Collatz.N04EpochFiniteMean

/-!
# Actual occupation weak-limit inputs for literal return stationarity

The Haar level premise and odd-offset support are derived from actual
occupation and weak convergence. The literal mean-nine return budget then
follows from its checked producer. Compact return invariance still requires
the fixed-cap integer/compact comparison and its boundary/error passage.
-/

namespace Collatz.N04OccupationLimitStationarity

noncomputable section

open Set MeasureTheory Filter TopologicalSpace
open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04ExcursionProcess
open Collatz.N04EpochRestartLaw Collatz.N04EpochLevelLaw Collatz.N04EpochStartup
open Collatz.N04LevelGridLimit Collatz.N04EpochOccupation Collatz.N04ActualEpochDefect
open scoped ENNReal BigOperators Topology Classical

local instance limitMeasurableState : MeasurableSpace State := ⊤
local instance limitMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance limitBorelZ2 : BorelSpace Z2 := ⟨rfl⟩
local instance limitFiniteNormalized (D : ℤ) (m : ℕ) :
    IsFiniteMeasure (normalizedEpochOccupation ⟨1, D⟩ m) := normalizedOccupation_finite D m

/-- Ordinary weak convergence of the actual normalized occupation along an
unbounded subsequence, expressed on real continuous compact-space tests. -/
def WeakOccupationLimit (D : ℤ) (s : ℕ → ℕ) (ν : Measure RawState) : Prop :=
  Tendsto s atTop atTop ∧ ∀ f : RawState → ℝ, Continuous f →
    Tendsto (fun i => ∫ z, f z ∂normalizedEpochOccupation ⟨1, D⟩ (s i)) atTop
      (𝓝 (∫ z, f z ∂ν))

theorem weak_limit_levelCell_real (D : ℤ) (s : ℕ → ℕ) (ν : Measure RawState)
    [IsFiniteMeasure ν] (hw : WeakOccupationLimit D s ν) (q : ℕ) (a : ZMod (2 ^ q)) :
    ν.real (N04LevelGridLimit.levelCell q a) = ((2 : ℝ) ^ q)⁻¹ := by
  have ht := hw.2 ((N04LevelGridLimit.levelCell q a).indicator (fun _ => (1 : ℝ)))
    (continuous_levelCell_indicator q a)
  change Tendsto (fun i => ∫ z,
    (N04LevelGridLimit.levelCell q a).indicator (1 : RawState → ℝ) z
    ∂normalizedEpochOccupation ⟨1, D⟩ (s i)) atTop
    (𝓝 (∫ z, (N04LevelGridLimit.levelCell q a).indicator (1 : RawState → ℝ) z ∂ν)) at ht
  have ht' : Tendsto (fun i =>
      (normalizedEpochOccupation ⟨1, D⟩ (s i)).real (N04LevelGridLimit.levelCell q a))
      atTop (𝓝 (ν.real (N04LevelGridLimit.levelCell q a))) := by
    simpa only [integral_indicator_one (N04LevelGridLimit.measurableSet_levelCell q a)] using ht
  exact tendsto_nhds_unique ht' ((actual_normalized_levelCell_limit D q a).comp hw.1)

private def levelCylinders : Set (Set Z2) :=
  {B | ∃ (q : ℕ) (x : Z2), B = cylinder q (dyadicResidue q x)}

private lemma levelCylinders_basis : IsTopologicalBasis levelCylinders := by
  apply isTopologicalBasis_of_isOpen_of_nhds
  · rintro _ ⟨q, x, rfl⟩
    exact (isOpen_discrete ({dyadicResidue q x} : Set (ZMod (2 ^ q)))).preimage
      (continuous_toZModPow q)
  · intro x U hx hU
    obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.mp hU x hx
    obtain ⟨q, hq⟩ := PadicInt.exists_pow_neg_lt (p := 2) hε
    refine ⟨Collatz.ShortcutPair.cylinder q (dyadicResidue q x), ⟨q, x, rfl⟩, ?_, ?_⟩
    · exact Set.mem_singleton _
    · rw [Collatz.ShortcutPair.cylinder, toZModPow_fiber_eq_closedBall]
      intro y hy
      exact hb (lt_of_le_of_lt hy hq)

private lemma residue_refine {q r : ℕ} (hqr : q ≤ r) {x y : Z2}
    (h : dyadicResidue r x = dyadicResidue r y) : dyadicResidue q x = dyadicResidue q y := by
  exact dyadicResidue_eq_of_dvd q ((pow_dvd_pow (2 : Z2) hqr).trans
    ((dyadicResidue_eq_iff_dvd r x y).mp h))

private lemma levelCylinders_pi : IsPiSystem levelCylinders := by
  rintro _ ⟨q, x, rfl⟩ _ ⟨r, y, rfl⟩ ⟨w, hwq, hwr⟩
  change dyadicResidue q w = dyadicResidue q x at hwq
  change dyadicResidue r w = dyadicResidue r y at hwr
  rcases le_total q r with hqr | hrq
  · refine ⟨r, y, Set.inter_eq_right.mpr ?_⟩
    intro z hz
    change dyadicResidue r z = dyadicResidue r y at hz
    exact (residue_refine hqr (hz.trans hwr.symm)).trans hwq
  · refine ⟨q, x, Set.inter_eq_left.mpr ?_⟩
    intro z hz
    change dyadicResidue q z = dyadicResidue q x at hz
    exact (residue_refine hrq (hz.trans hwq.symm)).trans hwr

/-- The Haar level law is a conclusion of actual fixed-grid convergence and
weak convergence, not a supplied premise of the return argument. -/
theorem actual_weak_limit_fst_haar (D : ℤ) (s : ℕ → ℕ) (ν : Measure RawState)
    [IsFiniteMeasure ν] (hw : WeakOccupationLimit D s ν) : ν.fst = haar := by
  have hcell (q : ℕ) (a : ZMod (2 ^ q)) : ν.fst (cylinder q a) = haar (cylinder q a) := by
    have hm : ν.fst (cylinder q a) = ν (N04LevelGridLimit.levelCell q a) := by
      rw [Measure.fst_apply (measurable_cylinder q a)]
      rfl
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν.fst _) (measure_ne_top haar _)).mp
    simpa [hm, haar_cylinder, measureReal_def] using weak_limit_levelCell_real D s ν hw q a
  have hgen : (inferInstance : MeasurableSpace Z2) =
      MeasurableSpace.generateFrom levelCylinders :=
    BorelSpace.measurable_eq.trans levelCylinders_basis.borel_eq_generateFrom
  apply MeasureTheory.ext_of_generate_finite levelCylinders hgen levelCylinders_pi
  · rintro _ ⟨q, x, rfl⟩
    exact hcell q (dyadicResidue q x)
  · have hzero : cylinder 0 (0 : ZMod (2 ^ 0)) = Set.univ := by
      ext x
      change (dyadicResidue 0 x : ZMod 1) = 0 ↔ True
      exact iff_true_intro (Subsingleton.elim (α := ZMod 1) _ _)
    simpa only [hzero] using hcell 0 0

theorem actual_weak_limit_probability (D : ℤ) (s : ℕ → ℕ) (ν : Measure RawState)
    [IsFiniteMeasure ν] (hw : WeakOccupationLimit D s ν) : IsProbabilityMeasure ν := by
  constructor
  have hm : ν.fst univ = ν univ := by
    rw [Measure.fst_apply MeasurableSet.univ, Set.preimage_univ]
  rw [← hm, actual_weak_limit_fst_haar D s ν hw, measure_univ]

def oddOffsets : Set RawState := {z | parityP z.2 = true}

theorem clopen_oddOffsets : IsClopen oddOffsets :=
  (clopen_parityP true).preimage continuous_snd

theorem epochLaw_ae_oddOffsets (p : State) (v : ℕ) : ∀ᵐ z ∂epochLaw p v, z ∈ oddOffsets := by
  rw [← map_epochCoordinate_epochStateLaw]
  apply (ae_map_iff (measurable_from_top (f := epochCoordinate)).aemeasurable
    clopen_oddOffsets.isClosed.measurableSet).mpr
  filter_upwards [epochStateLaw_ae_epoch p v] with q hq
  change parityP (q.offset : Z2) = true
  rw [parityP_intCast]
  exact parityZ_eq_true ((Collatz.N04EpochExtraction.integerEpoch_iff q).mp hq).2

theorem normalized_occupation_odd_compl_null (p : State) (m : ℕ) :
    normalizedEpochOccupation p m oddOffsetsᶜ = 0 := by
  have hn (v : ℕ) : epochLaw p v oddOffsetsᶜ = 0 := by
    have h := epochLaw_ae_oddOffsets p v
    rw [ae_iff] at h
    exact h
  have hoc : epochOccupation p m oddOffsetsᶜ = 0 := by
    rw [epochOccupation, sum_apply]
    simp_rw [hn]
    simp
  rw [normalizedEpochOccupation, smul_apply, smul_eq_mul, hoc, mul_zero]

theorem continuous_odd_compl_indicator :
    Continuous (oddOffsetsᶜ.indicator (fun _ : RawState => (1 : ℝ))) := by
  apply continuous_indicator
  · simp only [clopen_oddOffsets.compl.frontier_eq]
    intro z hz
    exact hz.elim
  · exact continuous_const.continuousOn

/-- Odd-offset support also survives the actual weak limit. -/
theorem actual_weak_limit_oddOffsets (D : ℤ) (s : ℕ → ℕ) (ν : Measure RawState)
    [IsFiniteMeasure ν] (hw : WeakOccupationLimit D s ν) : ∀ᵐ z ∂ν, parityP z.2 = true := by
  have hA := clopen_oddOffsets.compl.isClosed.measurableSet
  have ht := hw.2 (oddOffsetsᶜ.indicator (fun _ : RawState => (1 : ℝ)))
    continuous_odd_compl_indicator
  change Tendsto (fun i => ∫ z, oddOffsetsᶜ.indicator (1 : RawState → ℝ) z
    ∂normalizedEpochOccupation ⟨1, D⟩ (s i)) atTop
    (𝓝 (∫ z, oddOffsetsᶜ.indicator (1 : RawState → ℝ) z ∂ν)) at ht
  have ht' : Tendsto (fun i =>
      (normalizedEpochOccupation ⟨1, D⟩ (s i)).real oddOffsetsᶜ) atTop
      (𝓝 (ν.real oddOffsetsᶜ)) := by
    simpa only [integral_indicator_one hA] using ht
  have heq (i : ℕ) : (normalizedEpochOccupation ⟨1, D⟩ (s i)).real oddOffsetsᶜ = 0 := by
    rw [measureReal_def, normalized_occupation_odd_compl_null, ENNReal.toReal_zero]
  have hz : ν.real oddOffsetsᶜ = 0 :=
    tendsto_nhds_unique ht' (by simpa only [heq] using (tendsto_const_nhds :
      Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
  have hnull : ν oddOffsetsᶜ = 0 :=
    (ENNReal.toReal_eq_toReal_iff' (measure_ne_top ν _) (by finiteness)).mp
      (by simpa only [measureReal_def, ENNReal.toReal_zero] using hz)
  rw [ae_iff]
  exact hnull

/-- Literal finite return mean and endpoint probability of an actual weak
limit are discharged once its level/support conclusions have been derived. -/
theorem actual_weak_limit_return_budget (D : ℤ) (s : ℕ → ℕ) (ν : Measure RawState)
    [IsFiniteMeasure ν] (hw : WeakOccupationLimit D s ν) :
    occupationMass (epochRawLaw ν) ≤ 9 ∧ IsProbabilityMeasure (returnLaw (epochRawLaw ν)) := by
  let := actual_weak_limit_probability D s ν hw
  have hJ := actual_weak_limit_fst_haar D s ν hw
  have hodd := actual_weak_limit_oddOffsets D s ν hw
  exact ⟨epochRawLaw_occupationMass_le_nine ν hJ hodd,
    epochRawLaw_return_probability ν hJ hodd⟩

/-- The checked full killed-state defect vanishes for every signed initial
offset, including the startup even-offset holding phase. -/
theorem all_offset_normalized_killed_defect_limit (D : ℤ) (f : State → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hf : ∀ q, |f q| ≤ B) :
    Tendsto (fun m => occupationDefect ⟨1, D⟩ m f / epochNormalizer ⟨1, D⟩ m)
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hn := all_offset_epochNormalizer_tendsto_atTop D
  have ht : Tendsto (fun m => (2 * B) / epochNormalizer ⟨1, D⟩ m) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hn
  apply squeeze_zero' (Eventually.of_forall (fun _ => abs_nonneg _)) _ ht
  filter_upwards [hn.eventually_gt_atTop 0] with m hm
  rw [abs_div, abs_of_pos hm]
  exact div_le_div_of_nonneg_right (occupationDefect_abs_le _ m f B hB hf) hm.le

end
end Collatz.N04OccupationLimitStationarity
