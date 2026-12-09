import Collatz.N04AffineCurveStationary
import Collatz.N04HaarSplit
import Mathlib.Probability.Kernel.Invariance
import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.MeasureTheory.Measure.AbsolutelyContinuous

/-!
# Literal first-return occupation at the N04 epoch section

The raw law is `N04RawCompact.rawKernel`, with its two literal arithmetic rows.
The section is the odd-level, odd-offset subset of raw space. The surviving
measure at time `n` retains precisely paths with no positive section visit
through time `n`; the return measure records the first positive section visit.
All series are measure sums, so no path-space or stopping-time supplier is used.

The finite-mass and return-invariance premises remain explicit. This module does
not supply the holding bound, actual killed-excursion occupation limits, or any
deterministic integer-source result. Level absolute continuity is proved from
the arithmetic level shifts rather than assumed for the occupation lift.
-/

namespace Collatz.N04EpochOccupation

noncomputable section

open Set MeasureTheory ProbabilityTheory Function
open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04AffineCurveStationary
open scoped ENNReal ProbabilityTheory

local instance : MeasurableSpace Z2 := borel Z2
local instance : BorelSpace Z2 := ⟨rfl⟩

/-- The literal raw epoch section. -/
def epochSection : Set RawState :=
  {z | parityP z.1 = true ∧ parityP z.2 = true}

theorem clopen_epochSection : IsClopen epochSection :=
  ((clopen_parityP true).preimage continuous_fst).inter
    ((clopen_parityP true).preimage continuous_snd)

theorem measurableSet_epochSection : MeasurableSet epochSection :=
  clopen_epochSection.isClosed.measurableSet

/-- Convert epoch coordinates `(J,D)` to literal raw coordinates `(2J+1,D)`. -/
def epochEmbed (z : RawState) : RawState := (2 * z.1 + 1, z.2)

theorem continuous_epochEmbed : Continuous epochEmbed := by
  unfold epochEmbed
  fun_prop

def epochRawLaw (ν : Measure RawState) : Measure RawState := Measure.map epochEmbed ν

theorem epochRawLaw_restrict_section (ν : Measure RawState)
    (hodd : ∀ᵐ z ∂ν, parityP z.2 = true) :
    (epochRawLaw ν).restrict epochSection = epochRawLaw ν := by
  apply Measure.restrict_eq_self_of_ae_mem
  change ∀ᵐ z ∂Measure.map epochEmbed ν, z ∈ epochSection
  apply (ae_map_iff continuous_epochEmbed.measurable.aemeasurable
    measurableSet_epochSection).mpr
  filter_upwards [hodd] with z hz
  exact ⟨parityP_two_mul_add_one z.1, hz⟩

theorem epochRawLaw_fst (ν : Measure RawState) :
    (epochRawLaw ν).fst = Measure.map (fun J : Z2 => 2 * J + 1) ν.fst := by
  have hm : Measurable (fun J : Z2 => 2 * J + 1) := by fun_prop
  rw [epochRawLaw, Measure.fst,
    Measure.map_map measurable_fst continuous_epochEmbed.measurable,
    Measure.fst, Measure.map_map hm measurable_fst]
  rfl

/-- A normalized odd Haar chart is dominated by raw Haar. -/
theorem parityChartMeasure_one_ac : parityChartMeasure 1 ≪ haar := by
  intro B hBzero
  have h := congrArg (fun μ : Measure Z2 => μ B) parityHaarMixture_eq_haar
  change ((2 : ℝ≥0∞)⁻¹ • parityChartMeasure 0 +
    (2 : ℝ≥0∞)⁻¹ • parityChartMeasure 1) B = haar B at h
  rw [add_apply, smul_apply, smul_apply, smul_eq_mul,
    smul_eq_mul, hBzero] at h
  exact (mul_eq_zero.mp (add_eq_zero.mp h).2).resolve_left (by norm_num)

/-- The required initial level AC is produced from Haar epoch `J`, for any offset law. -/
theorem epochRawLaw_fst_ac (ν : Measure RawState) (hν : ν.fst = haar) :
    (epochRawLaw ν).fst ≪ haar := by
  rw [epochRawLaw_fst, hν]
  exact parityChartMeasure_one_ac

/-- One raw step, retaining only destinations outside the epoch section. -/
def killedKernel : Kernel RawState RawState :=
  rawKernel.restrict measurableSet_epochSection.compl

/-- One raw step, retaining only destinations in the epoch section. -/
def terminalKernel : Kernel RawState RawState :=
  rawKernel.restrict measurableSet_epochSection

/-- State law at raw time `n`, killed at the first positive section visit. -/
def alive (η : Measure RawState) : ℕ → Measure RawState
  | 0 => η
  | n + 1 => (rawKernel ∘ₘ alive η n).restrict epochSectionᶜ

/-- First-return endpoint mass at physical raw time `n+1`. -/
def returnAt (η : Measure RawState) (n : ℕ) : Measure RawState :=
  (rawKernel ∘ₘ alive η n).restrict epochSection

/-- Unnormalized raw occupation through the first positive section return. -/
def occupation (η : Measure RawState) : Measure RawState := Measure.sum (alive η)

/-- Literal first-positive-return endpoint law; it may have mass below one. -/
def returnLaw (η : Measure RawState) : Measure RawState := Measure.sum (returnAt η)

/-- The literal first-return kernel, including raw returns on exceptional fibres. -/
def literalReturnKernel : Kernel RawState RawState :=
  Kernel.sum (fun n : ℕ => terminalKernel ∘ₖ (killedKernel ^ n))

def occupationMass (η : Measure RawState) : ℝ≥0∞ := occupation η univ

def normalizedOccupation (η : Measure RawState) : Measure RawState :=
  (occupationMass η)⁻¹ • occupation η

@[simp] theorem alive_zero (η : Measure RawState) : alive η 0 = η := rfl

theorem restrict_comp (κ : Kernel RawState RawState) (μ : Measure RawState)
    (B : Set RawState) (hB : MeasurableSet B) :
    κ.restrict hB ∘ₘ μ = (κ ∘ₘ μ).restrict B := by
  ext C hC
  rw [Measure.bind_apply hC (Kernel.aemeasurable _), Measure.restrict_apply hC,
    Measure.bind_apply (hC.inter hB) κ.aemeasurable]
  apply lintegral_congr
  intro a
  exact Kernel.restrict_apply' κ hB a hC

theorem alive_eq_killed_pow (η : Measure RawState) (n : ℕ) :
    alive η n = (killedKernel ^ n) ∘ₘ η := by
  induction n with
  | zero =>
      change η = Kernel.id ∘ₘ η
      exact Measure.id_comp.symm
  | succ n ih =>
      rw [alive, ← restrict_comp, ih, Measure.comp_assoc]
      rw [_root_.pow_succ']
      rfl

theorem returnLaw_eq_literalReturnKernel (η : Measure RawState) :
    returnLaw η = literalReturnKernel ∘ₘ η := by
  ext B hB
  simp only [returnLaw, literalReturnKernel, Measure.sum_apply _ hB,
    Measure.bind_apply hB (Kernel.aemeasurable _), Kernel.sum_apply' _ _ hB]
  rw [lintegral_tsum (fun n => (Kernel.measurable_coe _ hB).aemeasurable)]
  apply tsum_congr
  intro n
  rw [← Measure.bind_apply hB (Kernel.aemeasurable _)]
  have hterm : returnAt η n = (terminalKernel ∘ₖ (killedKernel ^ n)) ∘ₘ η := by
    calc
      returnAt η n = terminalKernel ∘ₘ alive η n := by
        rw [terminalKernel, restrict_comp]
        rfl
      _ = terminalKernel ∘ₘ ((killedKernel ^ n) ∘ₘ η) := by rw [alive_eq_killed_pow]
      _ = (terminalKernel ∘ₖ (killedKernel ^ n)) ∘ₘ η :=
        Measure.comp_assoc (κ := killedKernel ^ n) (η := terminalKernel)
  exact congrArg (fun μ : Measure RawState => μ B) hterm

/-- Every live step splits into the next surviving mass and first-return mass. -/
theorem step_split (η : Measure RawState) (n : ℕ) :
    rawKernel ∘ₘ alive η n = alive η (n + 1) + returnAt η n := by
  exact (Measure.restrict_compl_add_restrict measurableSet_epochSection).symm

theorem occupation_eq_initial_add_tail (η : Measure RawState) :
    occupation η = η + Measure.sum (fun n => alive η (n + 1)) := by
  ext B hB
  simp only [occupation, Measure.sum_apply _ hB, add_apply]
  rw [tsum_eq_zero_add' CompleteLattice.summable, alive_zero]

/-- The exact stopped flow balance, before imposing stationarity or finite mean. -/
theorem occupation_balance (η : Measure RawState) :
    rawKernel ∘ₘ occupation η + η = occupation η + returnLaw η := by
  have hpush : rawKernel ∘ₘ occupation η =
      Measure.sum (fun n => alive η (n + 1)) + returnLaw η := by
    rw [occupation, Measure.bind_sum _ _ rawKernel.aemeasurable]
    simp_rw [step_split]
    exact (Measure.sum_add_sum _ _).symm
  rw [hpush, occupation_eq_initial_add_tail]
  ac_rfl

/-- Positive-time survivors never lie in the epoch section. -/
theorem alive_succ_restrict_section (η : Measure RawState) (n : ℕ) :
    (alive η (n + 1)).restrict epochSection = 0 := by
  rw [alive, Measure.restrict_restrict measurableSet_epochSection]
  simp

/-- A return interval visits the section exactly once before its endpoint. -/
theorem occupation_restrict_section (η : Measure RawState)
    (hη : η.restrict epochSection = η) :
    (occupation η).restrict epochSection = η := by
  rw [occupation_eq_initial_add_tail, Measure.restrict_add, hη,
    Measure.restrict_sum _ measurableSet_epochSection]
  simp only [alive_succ_restrict_section, Measure.sum_zero, add_zero]

/-- Kernel stationarity is exactly the existing literal fair-push statement. -/
theorem raw_comp_eq_fairPush (μ : Measure RawState) :
    rawKernel ∘ₘ μ = fairPush raw0 raw1 μ := by
  ext B hB
  have h₀ : MeasurableSet (raw0 ⁻¹' B) := continuous_raw0.measurable hB
  have h₁ : MeasurableSet (raw1 ⁻¹' B) := continuous_raw1.measurable hB
  have hf₀ : Measurable ((raw0 ⁻¹' B).indicator (fun _ : RawState => (1 : ℝ≥0∞))) :=
    measurable_const.indicator h₀
  have hf₁ : Measurable ((raw1 ⁻¹' B).indicator (fun _ : RawState => (1 : ℝ≥0∞))) :=
    measurable_const.indicator h₁
  rw [Measure.bind_apply hB rawKernel.aemeasurable]
  simp only [rawKernel_apply, add_apply, smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ hB]
  change (∫⁻ z, (2 : ℝ≥0∞)⁻¹ *
      (raw0 ⁻¹' B).indicator (fun _ => 1) z + (2 : ℝ≥0∞)⁻¹ *
      (raw1 ⁻¹' B).indicator (fun _ => 1) z ∂μ) = _
  have hsum : (∫⁻ z, (2 : ℝ≥0∞)⁻¹ *
      (raw0 ⁻¹' B).indicator (fun _ => 1) z + (2 : ℝ≥0∞)⁻¹ *
      (raw1 ⁻¹' B).indicator (fun _ => 1) z ∂μ) =
      (∫⁻ z, (2 : ℝ≥0∞)⁻¹ * (raw0 ⁻¹' B).indicator (fun _ => 1) z ∂μ) +
      (∫⁻ z, (2 : ℝ≥0∞)⁻¹ * (raw1 ⁻¹' B).indicator (fun _ => 1) z ∂μ) := by
    simpa only [Pi.mul_apply] using
      (lintegral_add_left (measurable_const.mul hf₀)
        (fun z => (2 : ℝ≥0∞)⁻¹ * (raw1 ⁻¹' B).indicator (fun _ => 1) z) (μ := μ))
  rw [hsum, lintegral_const_mul _ hf₀, lintegral_const_mul _ hf₁,
    lintegral_indicator_const h₀, lintegral_indicator_const h₁, one_mul, one_mul]
  simp only [fairPush, add_apply, smul_apply, smul_eq_mul,
    Measure.map_apply continuous_raw0.measurable hB,
    Measure.map_apply continuous_raw1.measurable hB]

theorem occupation_stationary (η : Measure RawState)
    (hfinite : occupationMass η < ∞) (hreturn : returnLaw η = η) :
    RawStationary (occupation η) := by
  let : IsFiniteMeasure (occupation η) := ⟨hfinite⟩
  have hηle : η ≤ occupation η := by
    simpa only [occupation, alive_zero] using Measure.le_sum (alive η) 0
  let : IsFiniteMeasure η := isFiniteMeasure_of_le (occupation η) hηle
  have h := occupation_balance η
  rw [hreturn] at h
  have h' : η + rawKernel ∘ₘ occupation η = η + occupation η := by
    simpa only [add_comm] using h
  have heq : rawKernel ∘ₘ occupation η = occupation η :=
    le_antisymm (Measure.le_of_add_le_add_left h'.le)
      (Measure.le_of_add_le_add_left h'.symm.le)
  exact ((raw_comp_eq_fairPush (occupation η)).symm.trans heq).symm

theorem normalizedOccupation_stationary (η : Measure RawState)
    (hfinite : occupationMass η < ∞) (hreturn : returnLaw η = η) :
    RawStationary (normalizedOccupation η) :=
  stationary_smul raw0 raw1 continuous_raw0.measurable continuous_raw1.measurable
    (occupation η) (occupation_stationary η hfinite hreturn) (occupationMass η)⁻¹

theorem normalizedOccupation_probability (η : Measure RawState)
    (hpositive : occupationMass η ≠ 0) (hfinite : occupationMass η < ∞) :
    IsProbabilityMeasure (normalizedOccupation η) := by
  constructor
  change ((occupationMass η)⁻¹ • occupation η) univ = 1
  rw [smul_apply, smul_eq_mul]
  exact ENNReal.inv_mul_cancel hpositive hfinite.ne

theorem normalizedOccupation_restrict_section (η : Measure RawState)
    (hη : η.restrict epochSection = η) :
    (normalizedOccupation η).restrict epochSection = (occupationMass η)⁻¹ • η := by
  rw [normalizedOccupation, Measure.restrict_smul, occupation_restrict_section η hη]

/-- Raw branch level changes are ordinary shifts by at most one. -/
theorem raw0_level_shift (z : RawState) :
    (raw0 z).1 = z.1 ∨ (raw0 z).1 = z.1 + 1 ∨ (raw0 z).1 = z.1 - 1 := by
  cases h : parityP z.2 <;> simp [raw0, h]

theorem raw1_level_shift (z : RawState) :
    (raw1 z).1 = z.1 ∨ (raw1 z).1 = z.1 + 1 ∨ (raw1 z).1 = z.1 - 1 := by
  cases h : parityP z.2 <;> simp [raw1, h]

theorem fst_map_ac_of_level_shifts (μ : Measure RawState) (f : RawState → RawState)
    (hf : Measurable f)
    (hshift : ∀ z, (f z).1 = z.1 ∨ (f z).1 = z.1 + 1 ∨ (f z).1 = z.1 - 1)
    (hμ : μ.fst ≪ haar) : (Measure.map f μ).fst ≪ haar := by
  refine Measure.AbsolutelyContinuous.mk fun B hB hBzero => ?_
  have hnull (k : Z2) : μ {z : RawState | z.1 + k ∈ B} = 0 := by
    have hm : Measurable (fun s : Z2 => s + k) := by fun_prop
    have hhaar : haar ((fun s : Z2 => s + k) ⁻¹' B) = 0 := by
      rw [← Measure.map_apply hm hB, map_add_right_eq_self haar k]
      exact hBzero
    have hlevel := hμ hhaar
    rw [Measure.fst_apply (hm hB)] at hlevel
    change μ {z : RawState | z.1 + k ∈ B} = 0 at hlevel
    exact hlevel
  have hsub : f ⁻¹' (Prod.fst ⁻¹' B) ⊆
      {z : RawState | z.1 + 0 ∈ B} ∪
        ({z : RawState | z.1 + 1 ∈ B} ∪ {z : RawState | z.1 + (-1) ∈ B}) := by
    intro z hz
    change (f z).1 ∈ B at hz
    rcases hshift z with h | h | h
    · rw [h] at hz
      refine Or.inl ?_
      change z.1 + 0 ∈ B
      simpa only [add_zero] using hz
    · rw [h] at hz
      exact Or.inr (Or.inl hz)
    · rw [h] at hz
      refine Or.inr (Or.inr ?_)
      change z.1 + (-1) ∈ B
      simpa only [sub_eq_add_neg] using hz
  rw [Measure.fst_apply hB, Measure.map_apply hf (measurable_fst hB)]
  exact measure_mono_null hsub
    (measure_union_null_iff.mpr ⟨hnull 0,
      measure_union_null_iff.mpr ⟨hnull 1, hnull (-1)⟩⟩)

theorem raw_comp_fst_ac (μ : Measure RawState) (hμ : μ.fst ≪ haar) :
    (rawKernel ∘ₘ μ).fst ≪ haar := by
  rw [raw_comp_eq_fairPush, fairPush, Measure.fst_add]
  simp only [Measure.fst]
  rw [Measure.map_smul, Measure.map_smul]
  · exact Measure.AbsolutelyContinuous.add_left
      ((fst_map_ac_of_level_shifts μ raw0 continuous_raw0.measurable raw0_level_shift hμ).smul_left
        (2 : ℝ≥0∞)⁻¹)
      ((fst_map_ac_of_level_shifts μ raw1 continuous_raw1.measurable raw1_level_shift hμ).smul_left
        (2 : ℝ≥0∞)⁻¹)
  · exact measurable_fst.aemeasurable
  · exact measurable_fst.aemeasurable

theorem alive_fst_ac (η : Measure RawState) (hη : η.fst ≪ haar) (n : ℕ) :
    (alive η n).fst ≪ haar := by
  induction n with
  | zero => exact hη
  | succ n ih =>
      exact (Measure.absolutelyContinuous_of_le
        (Measure.fst_mono Measure.restrict_le_self)).trans (raw_comp_fst_ac _ ih)

theorem occupation_fst_ac (η : Measure RawState) (hη : η.fst ≪ haar) :
    (occupation η).fst ≪ haar := by
  rw [occupation, Measure.fst_sum]
  exact Measure.absolutelyContinuous_sum_left (alive_fst_ac η hη)

theorem normalizedOccupation_fst_ac (η : Measure RawState) (hη : η.fst ≪ haar) :
    (normalizedOccupation η).fst ≪ haar := by
  rw [normalizedOccupation, Measure.fst, Measure.map_smul]
  · exact (occupation_fst_ac η hη).smul_left (occupationMass η)⁻¹
  · exact measurable_fst.aemeasurable

/-- All concrete inputs required by raw stationary uniqueness, with the literal
occupation lift and section identity. No lift stationarity or lift AC premise. -/
theorem normalizedOccupation_raw_uniqueness_inputs (η : Measure RawState)
    (hηsection : η.restrict epochSection = η) (hηlevel : η.fst ≪ haar)
    (hpositive : occupationMass η ≠ 0) (hfinite : occupationMass η < ∞)
    (hreturn : returnLaw η = η) :
    IsProbabilityMeasure (normalizedOccupation η) ∧
      RawStationary (normalizedOccupation η) ∧
      (normalizedOccupation η).fst ≪ haar ∧
      (normalizedOccupation η).restrict epochSection = (occupationMass η)⁻¹ • η :=
  ⟨normalizedOccupation_probability η hpositive hfinite,
    normalizedOccupation_stationary η hfinite hreturn,
    normalizedOccupation_fst_ac η hηlevel,
    normalizedOccupation_restrict_section η hηsection⟩

/-- Specialization to arbitrary odd-offset epoch laws with Haar `J`. The
return equation and finite positive mean are the exact remaining suppliers. -/
theorem epochRawLaw_uniqueness_inputs (ν : Measure RawState)
    (hodd : ∀ᵐ z ∂ν, parityP z.2 = true) (hJ : ν.fst = haar)
    (hpositive : occupationMass (epochRawLaw ν) ≠ 0)
    (hfinite : occupationMass (epochRawLaw ν) < ∞)
    (hreturn : returnLaw (epochRawLaw ν) = epochRawLaw ν) :
    IsProbabilityMeasure (normalizedOccupation (epochRawLaw ν)) ∧
      RawStationary (normalizedOccupation (epochRawLaw ν)) ∧
      (normalizedOccupation (epochRawLaw ν)).fst ≪ haar ∧
      (normalizedOccupation (epochRawLaw ν)).restrict epochSection =
        (occupationMass (epochRawLaw ν))⁻¹ • epochRawLaw ν :=
  normalizedOccupation_raw_uniqueness_inputs (epochRawLaw ν)
    (epochRawLaw_restrict_section ν hodd) (epochRawLaw_fst_ac ν hJ)
    hpositive hfinite hreturn

end
end Collatz.N04EpochOccupation
