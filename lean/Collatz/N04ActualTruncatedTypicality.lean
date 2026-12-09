import Collatz.N04OccupationFC

/-!
# Actual fixed-clock capped typicality

The fixed-cylinder supplier is the proved limit of the literal expected-count
occupation from the original signed offset. Caps and lags stay fixed before
the occupation limit. Removal of the physical cap remains a separate step.
-/

namespace Collatz.N04ActualTruncatedTypicality

noncomputable section

open MeasureTheory Filter Collatz.N04RawCompact Collatz.N04ClockControl
open Collatz.N04ClockTypicality Collatz.N04OccupationFC
open scoped Topology

local instance actualTypicalityMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance actualTypicalityBorelZ2 : BorelSpace Z2 := ⟨rfl⟩

theorem actual_truncated_clock_typicality (D : ℤ) (k L H : ℕ) :
    Tendsto (fun m => ∫ z,
      |chartTruncatedBias k L H z| -
        (∫ y : Z2, |chartTruncatedBias k L H (z.1, y)| ∂Collatz.ShortcutPair.haar)
      ∂chartOccupation D m) atTop (𝓝 0) := by
  exact truncated_clock_FC_transport_measure k L H (chartOccupation D)
    (N04OccupationFC.actual_fixedCylinderError_limit D (H + k + 3))

end
end Collatz.N04ActualTruncatedTypicality
