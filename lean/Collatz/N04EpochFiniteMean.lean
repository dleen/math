import Collatz.N04HoldingEnvelope
import Collatz.N04EpochHaar

/-!
# Actual finite return mean from Haar epoch levels

The holding supplier discharges finiteness of literal raw occupation.
Return invariance remains explicit for the exact mean-four conclusion.
-/

namespace Collatz.N04EpochOccupation

noncomputable section

open Set MeasureTheory Collatz.ShortcutPair Collatz.N04RawCompact
open Collatz.N04HoldingMean
open scoped ENNReal

local instance finiteMeanMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance finiteMeanBorelZ2 : BorelSpace Z2 := ⟨rfl⟩

theorem epochRawLaw_probability (ν : Measure RawState) [IsProbabilityMeasure ν] :
    IsProbabilityMeasure (epochRawLaw ν) := by
  constructor
  rw [epochRawLaw, Measure.map_apply continuous_epochEmbed.measurable MeasurableSet.univ,
    preimage_univ, measure_univ]

theorem epochRawLaw_fst_oddHaar (ν : Measure RawState) (hlevel : ν.fst = haar) :
    (epochRawLaw ν).fst = parityChartMeasure 1 := by
  rw [epochRawLaw_fst, hlevel]
  rfl

theorem epochRawLaw_occupationMass_le_nine (ν : Measure RawState) [IsProbabilityMeasure ν]
    (hlevel : ν.fst = haar) (hodd : ∀ᵐ z ∂ν, parityP z.2 = true) :
    occupationMass (epochRawLaw ν) ≤ 9 := by
  let : IsProbabilityMeasure (epochRawLaw ν) := epochRawLaw_probability ν
  exact literal_epoch_occupationMass_le_nine (epochRawLaw ν)
    (epochRawLaw_restrict_section ν hodd) (epochRawLaw_fst_oddHaar ν hlevel)

theorem epochRawLaw_finite_occupation (ν : Measure RawState) [IsProbabilityMeasure ν]
    (hlevel : ν.fst = haar) (hodd : ∀ᵐ z ∂ν, parityP z.2 = true) :
    occupationMass (epochRawLaw ν) < ∞ :=
  (epochRawLaw_occupationMass_le_nine ν hlevel hodd).trans_lt (by norm_num)

theorem epochRawLaw_return_probability (ν : Measure RawState) [IsProbabilityMeasure ν]
    (hlevel : ν.fst = haar) (hodd : ∀ᵐ z ∂ν, parityP z.2 = true) :
    IsProbabilityMeasure (returnLaw (epochRawLaw ν)) := by
  let : IsProbabilityMeasure (epochRawLaw ν) := epochRawLaw_probability ν
  exact returnLaw_probability_of_finite_occupation _
    (epochRawLaw_finite_occupation ν hlevel hodd)

/-- The actual invariant return law has mean four, with no remaining
holding-cost or finite-mean supplier in the statement. -/
theorem epochRawLaw_mean_eq_four_of_return_invariant (ν : Measure RawState)
    [IsProbabilityMeasure ν] (hlevel : ν.fst = haar)
    (hodd : ∀ᵐ z ∂ν, parityP z.2 = true)
    (hreturn : returnLaw (epochRawLaw ν) = epochRawLaw ν) :
    occupationMass (epochRawLaw ν) = 4 := by
  let : IsProbabilityMeasure (epochRawLaw ν) := epochRawLaw_probability ν
  exact occupationMass_eq_four _ (epochRawLaw_restrict_section ν hodd)
    (epochRawLaw_fst_ac ν hlevel) (epochRawLaw_finite_occupation ν hlevel hodd) hreturn

theorem epochRawLaw_normalizedOccupation_eq_rawHaar (ν : Measure RawState)
    [IsProbabilityMeasure ν] (hlevel : ν.fst = haar)
    (hodd : ∀ᵐ z ∂ν, parityP z.2 = true)
    (hreturn : returnLaw (epochRawLaw ν) = epochRawLaw ν) :
    normalizedOccupation (epochRawLaw ν) = rawHaar := by
  let : IsProbabilityMeasure (epochRawLaw ν) := epochRawLaw_probability ν
  exact normalizedOccupation_eq_rawHaar _ (epochRawLaw_fst_ac ν hlevel)
    (epochRawLaw_finite_occupation ν hlevel hodd) hreturn

theorem epochRawLaw_invariant_eq_sectionHaar (ν : Measure RawState)
    [IsProbabilityMeasure ν] (hlevel : ν.fst = haar)
    (hodd : ∀ᵐ z ∂ν, parityP z.2 = true)
    (hreturn : returnLaw (epochRawLaw ν) = epochRawLaw ν) :
    epochRawLaw ν = (4 : ℝ≥0∞) • rawHaar.restrict epochSection := by
  let : IsProbabilityMeasure (epochRawLaw ν) := epochRawLaw_probability ν
  exact invariantReturnLaw_eq_sectionHaar _ (epochRawLaw_restrict_section ν hodd)
    (epochRawLaw_fst_ac ν hlevel) (epochRawLaw_finite_occupation ν hlevel hodd) hreturn

end
end Collatz.N04EpochOccupation
