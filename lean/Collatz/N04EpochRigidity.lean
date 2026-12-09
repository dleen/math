import Collatz.N04EpochOccupation
import Collatz.N04StationaryUniqueness

/-!
# Literal return occupation is product Haar

Finite mean and invariance are stated for the defined first-return law.
Stationarity and level absolute continuity of its lift are proved inputs.
-/

namespace Collatz.N04EpochOccupation

noncomputable section

open MeasureTheory Collatz.ShortcutPair Collatz.N04RawCompact
open scoped ENNReal

local instance : MeasurableSpace Z2 := borel Z2
local instance : BorelSpace Z2 := ⟨rfl⟩

/-- An initial probability gives positive occupation mass automatically. -/
theorem occupationMass_ne_zero (η : Measure RawState) [IsProbabilityMeasure η] :
    occupationMass η ≠ 0 := by
  have hle : η ≤ occupation η := by
    simpa only [occupation, alive_zero] using Measure.le_sum (alive η) 0
  have hmass : (1 : ℝ≥0∞) ≤ occupationMass η := by
    simpa only [measure_univ, occupationMass] using hle Set.univ
  exact ne_of_gt (zero_lt_one.trans_le hmass)

/-- The defined finite-mean invariant return law has literal product-Haar
raw occupation. No stationarity or AC premise for the lift is assumed. -/
theorem normalizedOccupation_eq_rawHaar (η : Measure RawState) [IsProbabilityMeasure η]
    (hlevel : η.fst ≪ haar) (hfinite : occupationMass η < ∞)
    (hreturn : returnLaw η = η) : normalizedOccupation η = rawHaar := by
  let : IsProbabilityMeasure (normalizedOccupation η) :=
    normalizedOccupation_probability η (occupationMass_ne_zero η) hfinite
  exact raw_stationary_eq_rawHaar_of_fst_ac _
    (normalizedOccupation_stationary η hfinite hreturn)
    (normalizedOccupation_fst_ac η hlevel)

/-- The exact Haar section identity for the original invariant return law. -/
theorem rawHaar_restrict_section_eq (η : Measure RawState) [IsProbabilityMeasure η]
    (hsection : η.restrict epochSection = η) (hlevel : η.fst ≪ haar)
    (hfinite : occupationMass η < ∞) (hreturn : returnLaw η = η) :
    rawHaar.restrict epochSection = (occupationMass η)⁻¹ • η := by
  rw [← normalizedOccupation_eq_rawHaar η hlevel hfinite hreturn]
  exact normalizedOccupation_restrict_section η hsection

end
end Collatz.N04EpochOccupation
