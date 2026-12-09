import Collatz.N04FinitePrecision
import Collatz.N04AffineCurveStationary

/-!
# Literal finite-measure cell pairings for N04

The masses are the actual pushforward joint-residue cell masses of a finite
measure on the raw compact space. Finite-precision integration is identified
with the critical-cell pairing. Precision and Haar energy for the character
iterates are supplied by the concrete raw modules; only critical collision
decay is left as the named hypothesis of the vanishing-integral consumer.
-/

namespace Collatz.N04RawCompact

noncomputable section

open Set MeasureTheory Filter Topology
open scoped BigOperators ENNReal

local instance : MeasurableSpace Z2 := borel Z2
local instance : BorelSpace Z2 := ⟨rfl⟩

/-- Real masses of the actual joint residue cells, in the consumer's finite indexing. -/
def jointCellMass (alpha : Measure RawState) (q : ℕ)
    (i : Collatz.N04CriticalCollision.JointCell q) : ℝ :=
  (Measure.map (jointResidue q) alpha).real {(residuePairEquivJointCell q).symm i}

theorem jointCellMass_nonneg (alpha : Measure RawState) (q : ℕ)
    (i : Collatz.N04CriticalCollision.JointCell q) : 0 ≤ jointCellMass alpha q i :=
  measureReal_nonneg

theorem jointCellMass_eq_preimage (alpha : Measure RawState) (q : ℕ)
    (i : Collatz.N04CriticalCollision.JointCell q) :
    jointCellMass alpha q i =
      alpha.real (jointResidue q ⁻¹' {(residuePairEquivJointCell q).symm i}) := by
  simp only [jointCellMass, measureReal_def, Measure.map_apply
    (continuous_jointResidue q).measurable (measurableSet_singleton _)]

/-- Literal integration of every joint-precision test against any finite raw measure. -/
theorem integral_eq_cellPairing (alpha : Measure RawState) [IsFiniteMeasure alpha]
    (q : ℕ) (f : RawState → ℂ) (hf : JointPrecision q f) :
    ∫ z, f z ∂alpha =
      Collatz.N04CriticalCollision.cellPairing (jointCellMass alpha q) (finiteCellValues q f) := by
  let mu := Measure.map (jointResidue q) alpha
  let : IsFiniteMeasure mu := alpha.isFiniteMeasure_map (jointResidue q)
  have hF : Continuous (gridValues q f) := continuous_of_discreteTopology
  have hi : Integrable (gridValues q f) mu :=
    hF.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have heq : f = gridValues q f ∘ jointResidue q :=
    (funext (gridValues_jointResidue hf)).symm
  conv_lhs => rw [heq]
  simp only [Function.comp_apply]
  rw [← integral_map_of_stronglyMeasurable (continuous_jointResidue q).measurable
    hF.stronglyMeasurable, integral_fintype hi]
  unfold Collatz.N04CriticalCollision.cellPairing jointCellMass finiteCellValues
  simp only [Function.comp_apply, Complex.real_smul]
  exact (Equiv.sum_comp (residuePairEquivJointCell q).symm
    (fun a => ((mu.real {a} : ℝ) : ℂ) * gridValues q f a)).symm

/-- The exact critical rescaling of the actual raw measure's joint cell masses. -/
def measureCriticalCollision (alpha : Measure RawState) (q : ℕ) : ℝ :=
  Collatz.N04CriticalCollision.criticalCollision q (jointCellMass alpha q)

theorem measureCriticalCollision_nonneg (alpha : Measure RawState) (q : ℕ) :
    0 ≤ measureCriticalCollision alpha q :=
  Collatz.N04CriticalCollision.criticalCollision_nonneg q (jointCellMass alpha q)

/-- The collision premise is the literal sum of squared real joint cell masses. -/
theorem measureCriticalCollision_eq_grid_sum (alpha : Measure RawState) (q : ℕ) :
    measureCriticalCollision alpha q = (2 : ℝ) ^ q *
      ∑ a : ResiduePair q, ((Measure.map (jointResidue q) alpha).real {a}) ^ 2 := by
  unfold measureCriticalCollision Collatz.N04CriticalCollision.criticalCollision
    Collatz.N04CriticalCollision.collision jointCellMass
  rw [Equiv.sum_comp (residuePairEquivJointCell q).symm
    (fun a => ((Measure.map (jointResidue q) alpha).real {a}) ^ 2)]

/-- Collision decay at the growing precision used by a fixed character. -/
def HasCriticalCollisionDecay (alpha : Measure RawState) (q0 : ℕ) : Prop :=
  Tendsto (fun n : ℕ => measureCriticalCollision alpha (n + q0)) atTop (𝓝 0)

theorem hasCriticalCollisionDecay_iff_grid_sum (alpha : Measure RawState) (q0 : ℕ) :
    HasCriticalCollisionDecay alpha q0 ↔
      Tendsto (fun n : ℕ => (2 : ℝ) ^ (n + q0) *
        ∑ a : ResiduePair (n + q0),
          ((Measure.map (jointResidue (n + q0)) alpha).real {a}) ^ 2) atTop (𝓝 0) := by
  unfold HasCriticalCollisionDecay
  simp only [measureCriticalCollision_eq_grid_sum]

/-- A collision theorem at all increasing precisions supplies every fixed precision shift. -/
theorem hasCriticalCollisionDecay_of_tendsto (alpha : Measure RawState)
    (hcollision : Tendsto (measureCriticalCollision alpha) atTop (𝓝 0)) (q0 : ℕ) :
    HasCriticalCollisionDecay alpha q0 := by
  unfold HasCriticalCollisionDecay
  change Tendsto (measureCriticalCollision alpha ∘ (fun n : ℕ => n + q0)) atTop (𝓝 0)
  apply hcollision.comp
  refine tendsto_atTop.mpr ?_
  intro q
  exact Filter.eventually_atTop.mpr ⟨q, fun n hn => by omega⟩

/-- U8 with the actual finite measure and actual raw character operator iterate. -/
theorem raw_character_integral_sq_le (alpha : Measure RawState) [IsFiniteMeasure alpha]
    (L k frequency n : ℕ) (c : ZMod (2 ^ L) → ℂ) (hfrequency : Odd frequency) :
    ‖∫ z, (rawComplexOperator^[n]) (cylinderCharacter L k frequency c) z ∂alpha‖ ^ 2 ≤
      (((2 : ℝ) ^ characterEnergyOnset L k * ‖cylinderCharacterL2 L k frequency c‖ ^ 2) *
        (2 : ℝ) ^ characterJointPrecision L k) *
          measureCriticalCollision alpha (n + characterJointPrecision L k) := by
  rw [integral_eq_cellPairing alpha (n + characterJointPrecision L k) _
    (raw_character_iterate_jointPrecision L k frequency n c)]
  exact Collatz.N04CriticalCollision.critical_pairing_sq_le n (characterJointPrecision L k)
    ((2 : ℝ) ^ characterEnergyOnset L k * ‖cylinderCharacterL2 L k frequency c‖ ^ 2)
    (jointCellMass alpha _) (finiteCellValues _ _)
    (jointCellMass_nonneg alpha _) (raw_character_finiteCell_energy_bound L k frequency n c hfrequency)

/-- Critical collision little-o is the only mathematical premise left in this consumer. -/
theorem raw_character_integral_tendsto_zero (alpha : Measure RawState) [IsFiniteMeasure alpha]
    (L k frequency : ℕ) (c : ZMod (2 ^ L) → ℂ) (hfrequency : Odd frequency)
    (hcollision : HasCriticalCollisionDecay alpha (characterJointPrecision L k)) :
    Tendsto (fun n : ℕ => ∫ z,
      (rawComplexOperator^[n]) (cylinderCharacter L k frequency c) z ∂alpha) atTop (𝓝 0) := by
  exact Collatz.N04CriticalCollision.tendsto_zero_of_norm_sq_le _ _
    (((2 : ℝ) ^ characterEnergyOnset L k * ‖cylinderCharacterL2 L k frequency c‖ ^ 2) *
      (2 : ℝ) ^ characterJointPrecision L k)
    (fun n => raw_character_integral_sq_le alpha L k frequency n c hfrequency) hcollision

/-- A supplied stationary mean is zero after the actual integral limit is discharged. -/
theorem raw_character_mean_eq_zero (alpha : Measure RawState) [IsFiniteMeasure alpha]
    (L k frequency : ℕ) (c : ZMod (2 ^ L) → ℂ) (hfrequency : Odd frequency)
    (hcollision : HasCriticalCollisionDecay alpha (characterJointPrecision L k))
    (hmean : ∀ n : ℕ, ∫ z,
      (rawComplexOperator^[n]) (cylinderCharacter L k frequency c) z ∂alpha =
        ∫ z, cylinderCharacter L k frequency c z ∂alpha) :
    ∫ z, cylinderCharacter L k frequency c z ∂alpha = 0 := by
  have hlim := raw_character_integral_tendsto_zero alpha L k frequency c hfrequency hcollision
  simp only [hmean] at hlim
  exact tendsto_nhds_unique tendsto_const_nhds hlim

/-- A finite literal stationary raw law preserves integrals of continuous tests. -/
theorem integral_rawComplexOperator_stationary (mu : Measure RawState) [IsFiniteMeasure mu]
    (hmu : Collatz.N04AffineCurveStationary.RawStationary mu)
    (f : RawState → ℂ) (hf : Continuous f) :
    ∫ z, rawComplexOperator f z ∂mu = ∫ z, f z ∂mu := by
  have hm : mu = (2 : ℝ≥0∞)⁻¹ • Measure.map raw0 mu +
      (2 : ℝ≥0∞)⁻¹ • Measure.map raw1 mu := hmu
  let : IsFiniteMeasure (Measure.map raw0 mu) := mu.isFiniteMeasure_map raw0
  let : IsFiniteMeasure (Measure.map raw1 mu) := mu.isFiniteMeasure_map raw1
  have hi0 : Integrable f (Measure.map raw0 mu) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hi1 : Integrable f (Measure.map raw1 mu) :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h0 : Integrable (fun z => f (raw0 z)) mu :=
    (hf.comp continuous_raw0).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h1 : Integrable (fun z => f (raw1 z)) mu :=
    (hf.comp continuous_raw1).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hmean : ∫ z, f z ∂mu =
      ((∫ z, f (raw0 z) ∂mu) + (∫ z, f (raw1 z) ∂mu)) / 2 := by
    calc
      ∫ z, f z ∂mu = ∫ z, f z ∂((2 : ℝ≥0∞)⁻¹ • Measure.map raw0 mu +
          (2 : ℝ≥0∞)⁻¹ • Measure.map raw1 mu) := congrArg (fun nu => ∫ z, f z ∂nu) hm
      _ = _ := by
        rw [integral_add_measure (hi0.smul_measure (by norm_num))
          (hi1.smul_measure (by norm_num)), integral_smul_measure, integral_smul_measure,
          integral_map_of_stronglyMeasurable continuous_raw0.measurable hf.stronglyMeasurable,
          integral_map_of_stronglyMeasurable continuous_raw1.measurable hf.stronglyMeasurable]
        norm_num only [ENNReal.toReal_inv, ENNReal.toReal_ofNat, Complex.real_smul]
        push_cast
        ring
  unfold rawComplexOperator
  rw [integral_div, integral_add h0 h1]
  exact hmean.symm

theorem raw_character_stationary_mean (mu : Measure RawState) [IsFiniteMeasure mu]
    (hmu : Collatz.N04AffineCurveStationary.RawStationary mu)
    (L k frequency n : ℕ) (c : ZMod (2 ^ L) → ℂ) :
    ∫ z, (rawComplexOperator^[n]) (cylinderCharacter L k frequency c) z ∂mu =
      ∫ z, cylinderCharacter L k frequency c z ∂mu := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', integral_rawComplexOperator_stationary mu hmu _
      (raw_character_iterate_jointPrecision L k frequency n c).continuous]
    exact ih

/-- Actual raw stationarity and critical collision decay annihilate the fixed offset character. -/
theorem raw_stationary_character_mean_eq_zero (mu : Measure RawState) [IsFiniteMeasure mu]
    (hmu : Collatz.N04AffineCurveStationary.RawStationary mu)
    (L k frequency : ℕ) (c : ZMod (2 ^ L) → ℂ) (hfrequency : Odd frequency)
    (hcollision : HasCriticalCollisionDecay mu (characterJointPrecision L k)) :
    ∫ z, cylinderCharacter L k frequency c z ∂mu = 0 := by
  exact raw_character_mean_eq_zero mu L k frequency c hfrequency hcollision
    (fun n => raw_character_stationary_mean mu hmu L k frequency n c)

end
end Collatz.N04RawCompact
