import Collatz.N04CanonicalPhysicalTail
import Collatz.N04CanonicalTapeLaw
import Collatz.ShortcutPairHaarLaw

/-!
# Canonical N04 under the literal Haar seed law

The already proved finite-horizon Haar/driver identity transfers the final
physical tail to actual Haar states. The floor is the exact real deadline
for the integer absorption clock. No new source-law premise is supplied.
-/

namespace Collatz.N04CanonicalHaarTail

noncomputable section

open Set MeasureTheory Filter
open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04ClockMartingale
open Collatz.N04StoppedHoldingMoments Collatz.N04DepartureLawTransfer
open Collatz.N04AEDepartureLawTransfer Collatz.N04CanonicalClockDecomposition
open Collatz.N04CanonicalTapeLaw Collatz.N04CanonicalPhysicalTail
open scoped Topology Classical

local instance haarTailMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance haarTailBorelZ2 : BorelSpace Z2 := ⟨rfl⟩

theorem canonical_tail_eq_haar_survival (t : ℝ) (ht : 0 ≤ t) :
    clockTapeLaw.real {Z | t < (canonicalAbsorptionTime Z : ℝ)} =
      Collatz.ShortcutPair.haar.real {x : Z2 | stateAt 0 1 x (Nat.floor t) ≠ absorbed} := by
  have he : {Z | t < (canonicalAbsorptionTime Z : ℝ)} =ᵐ[clockTapeLaw]
      {Z | canonicalPath (Nat.floor t) Z ≠ absorbed} := by
    filter_upwards [canonicalAbsorbs_ae] with Z hZ
    rw [← Nat.floor_lt ht]
    constructor
    · exact fun h => preabsorption_nonabsorbed Z h
    · intro hn
      by_contra h
      have hle : canonicalAbsorptionTime Z ≤ Nat.floor t := le_of_not_gt h
      have hhit := canonicalPath_absorbed_add (canonicalAbsorptionTime Z)
        (Nat.floor t - canonicalAbsorptionTime Z) Z (canonicalAbsorptionTime_hits Z hZ)
      rw [Nat.add_sub_of_le hle] at hhit
      exact hn hhit
  rw [measureReal_congr he]
  have hp : {Z | canonicalPath (Nat.floor t) Z ≠ absorbed} =
      {Z | driverRun advance (Nat.floor t) (⟨0, 1⟩ : State) Z ≠ absorbed} := by
    ext Z
    change canonicalPath (Nat.floor t) Z ≠ absorbed ↔
      driverRun advance (Nat.floor t) (⟨0, 1⟩ : State) Z ≠ absorbed
    rw [canonicalPath_eq_driverRun]
  rw [hp, tape_nonabsorbed]
  exact (haar_nonabsorbed 0 1 (Nat.floor t)).symm

/-- The final constant for the actual Haar canonical pair survival law. -/
theorem canonical_haar_absorption_tail :
    Tendsto (fun t => Real.sqrt t * Collatz.ShortcutPair.haar.real
      {x : Z2 | stateAt 0 1 x (Nat.floor t) ≠ absorbed}) atTop
      (𝓝 (2 * (∫ Z, (canonicalFiniteDepartureCount Z : ℝ) ∂clockTapeLaw) /
        Real.sqrt Real.pi)) := by
  apply canonical_physical_tail.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [canonical_tail_eq_haar_survival t ht]

end
end Collatz.N04CanonicalHaarTail
