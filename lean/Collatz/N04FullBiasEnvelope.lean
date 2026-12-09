import Collatz.N04FullHaarCesaroBound
import Collatz.N04PredictableBiasTypicality

/-!+# The concrete full Haar envelope consumed by actual occupation

The cap k is fixed before the lag window L tends to infinity. The full
observer and its level coordinate are those of the literal first-return
kernel; the bound is uniform over every compact epoch level J.
-/

namespace Collatz.N04FullBiasEnvelope

noncomputable section

open Set MeasureTheory Filter
open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04EpochOccupation
open Collatz.N04ClockTypicality Collatz.N04ActualTypicality
open Collatz.N04FullTypicalityTransport Collatz.N04FullHaarCesaroBound
open Collatz.N04PredictableBiasTypicality
open scoped ENNReal Topology Classical

local instance fullBiasMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance fullBiasBorelZ2 : BorelSpace Z2 := ⟨rfl⟩

/-- Explicit full-observer Haar envelope bound, with fixed cap k. -/
def haarBiasBound (k L : ℕ) : ℝ :=
  ((k : ℝ) + 1) * Real.sqrt (2 * (k + 2 : ℕ) / (L + 1 : ℕ))

theorem haarBiasBound_nonneg (k L : ℕ) : 0 ≤ haarBiasBound k L := by
  unfold haarBiasBound
  positivity

/-- The literal chart preserves both physical coordinates s=2J+1 and
D=2W+1. No source level or offset distribution is refreshed. -/
theorem levelHaarEnvelope_le (k L : ℕ) (J : Z2) (hL : 0 < L) :
    levelHaarEnvelope k L J ≤ haarBiasBound k L := by
  have h := fullCesaroBias_Haar_abs_le k (k + 2) L (2 * J + 1) hL (by omega)
  simpa only [levelHaarEnvelope, chartFullBias, epochEmbed, oddChart, haarBiasBound] using h

theorem levelHaarEnvelope_nonneg (k L : ℕ) (J : Z2) :
    0 ≤ levelHaarEnvelope k L J := integral_nonneg (fun _ => abs_nonneg _)

/-- The concrete coefficient vanishes with L at every fixed cap k. -/
theorem haarBiasBound_tendsto_zero (k : ℕ) :
    Tendsto (haarBiasBound k) atTop (𝓝 0) := by
  have hden : Tendsto (fun L : ℕ => ((L + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have hdiv : Tendsto (fun L : ℕ => (2 : ℝ) * (k + 2 : ℕ) / (L + 1 : ℕ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hden
  have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hdiv
  change Tendsto (fun L : ℕ => ((k : ℝ) + 1) *
    Real.sqrt (2 * ((k + 2 : ℕ) : ℝ) / ((L + 1 : ℕ) : ℝ))) atTop (𝓝 0)
  simpa only [Function.comp_def, Real.sqrt_zero, mul_zero] using hsqrt.const_mul ((k : ℝ) + 1)

/-- Uniform level envelope decay, in the exact quantifier order used by
the actual prefix expectation and the final dyadic rare-event payment. -/
theorem levelHaarEnvelope_uniform_tendsto_zero (k : ℕ) :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ L ≥ N, ∀ J : Z2,
      0 ≤ levelHaarEnvelope k L J ∧ levelHaarEnvelope k L J < ε := by
  intro ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp ((haarBiasBound_tendsto_zero k).eventually_lt_const hε)
  refine ⟨max N 1, ?_⟩
  intro L hL J
  have hpos : 0 < L := by omega
  exact ⟨levelHaarEnvelope_nonneg k L J,
    (levelHaarEnvelope_le k L J hpos).trans_lt (hN L (by omega))⟩

theorem levelHaarEnvelope_tendsto_zero (k : ℕ) (J : Z2) :
    Tendsto (fun L => levelHaarEnvelope k L J) atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (haarBiasBound_tendsto_zero k)
  · exact Eventually.of_forall (fun L => levelHaarEnvelope_nonneg k L J)
  · filter_upwards [eventually_ge_atTop 1] with L hL
    exact levelHaarEnvelope_le k L J (by omega)

end
end Collatz.N04FullBiasEnvelope
