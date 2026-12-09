import Collatz.N04FourierDetermination
import Collatz.N04DensityTruncation

/-!
# Raw stationary uniqueness with absolutely continuous level marginal

This consumer composes literal conditional-collision and density-truncation
estimates with Fourier determination of the actual raw compact law.
-/

namespace Collatz.N04RawCompact

noncomputable section

open MeasureTheory Collatz.ShortcutPair

local instance : MeasurableSpace Z2 := borel Z2
local instance : BorelSpace Z2 := ⟨rfl⟩

/-- Every actual raw stationary probability with Haar-AC level marginal is product Haar. -/
theorem raw_stationary_eq_rawHaar_of_fst_ac
    (μ : Measure RawState) [IsProbabilityMeasure μ]
    (hμ : Collatz.N04AffineCurveStationary.RawStationary μ) (hlevel : μ.fst ≪ haar) :
    μ = rawHaar := by
  exact raw_stationary_eq_rawHaar_of_character_vanishing μ hμ
    (fun L k frequency c hfrequency =>
      Collatz.N04DensityTruncation.stationary_character_mean_eq_zero
        μ hμ hlevel L k frequency c hfrequency)

end
end Collatz.N04RawCompact
