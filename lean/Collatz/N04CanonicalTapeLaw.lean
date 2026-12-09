import Collatz.N04StoppedHoldingMoments
import Collatz.ShortcutPairHaarLaw
import Collatz.ShortcutPair

/-!
# The actual Haar pair process and its chronological fair tape law

At every finite horizon, all real statistics of the full canonical integer
state have the same expectation under Haar and under the IID tape. This uses
the exact residue/word bijection already proved for the actual pair, and does
not assume a new Markov law for selected departures or conditioned paths.
-/

namespace Collatz.N04CanonicalTapeLaw

noncomputable section

open Set MeasureTheory Filter
open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04ClockControl
open Collatz.N04ClockMartingale Collatz.N04StoppedHoldingMoments
open scoped BigOperators Topology
open scoped Classical

local instance canonicalTapeMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance canonicalTapeBorelZ2 : BorelSpace Z2 := ⟨rfl⟩

/-- Exact finite-state statistics of the actual Haar pair. No boundedness or
global measurability assumption on the statistic is needed at a finite horizon. -/
theorem integral_haar_stateAt (n : ℕ) (p : State) (f : State → ℝ) :
    (∫ x : Z2, f (stateAt p.level p.offset x n) ∂haar) =
      Binary.expect advance n f p := by
  simp_rw [stateAt_eq_residue]
  change (∫ x : Z2, (fun r : ZMod (2 ^ n) =>
    f (integerStateAt p.level p.offset (r.val : ℤ) n)) (dyadicResidue n x) ∂haar) = _
  have h := integral_offsetGrid n (fun r : ZMod (2 ^ n) =>
    f (integerStateAt p.level p.offset (r.val : ℤ) n))
  rw [expect_eq_residue_average]
  simpa only [ZMod.card, Nat.cast_pow, Nat.cast_ofNat] using h

/-- The full canonical Haar process and the chronological fair driver have
the same finite-horizon state statistics, with the zero-level swap retained. -/
theorem integral_haar_eq_tape (n : ℕ) (p : State) (f : State → ℝ) :
    (∫ x : Z2, f (stateAt p.level p.offset x n) ∂haar) =
      ∫ Z, f (driverRun advance n p Z) ∂clockTapeLaw := by
  rw [integral_haar_stateAt, integral_driverRun]

theorem measurableSet_tape_nonabsorbed (n : ℕ) (p : State) :
    MeasurableSet {Z : Tape | driverRun advance n p Z ≠ absorbed} := by
  have hm := measurable_driverReward advance n p
    (fun q : State => if q = absorbed then (0 : ℝ) else 1)
  have hset := (measurableSet_singleton (1 : ℝ)).preimage hm
  have heq : {Z : Tape | driverRun advance n p Z ≠ absorbed} =
      (fun Z : Tape => if driverRun advance n p Z = absorbed then (0 : ℝ) else 1) ⁻¹'
        {(1 : ℝ)} := by
    ext Z
    by_cases h : driverRun advance n p Z = absorbed <;> simp [h]
  rw [heq]
  exact hset

/-- Exact IID-tape survival probability, rather than an assumed law adapter. -/
theorem tape_nonabsorbed (n : ℕ) (p : State) :
    clockTapeLaw.real {Z | driverRun advance n p Z ≠ absorbed} =
      Binary.survival advance (fun q => q = absorbed) n p := by
  rw [survival_eq_expect_nonabsorbed, ← integral_driverRun]
  let E : Set Tape := {Z | driverRun advance n p Z ≠ absorbed}
  have heq : (fun Z : Tape => if driverRun advance n p Z = absorbed then (0 : ℝ) else 1) =
      E.indicator (fun _ : Tape => (1 : ℝ)) := by
    funext Z
    by_cases h : driverRun advance n p Z = absorbed <;> simp [E, h]
  rw [heq, integral_indicator (measurableSet_tape_nonabsorbed n p), integral_const]
  simp only [Measure.real, Measure.restrict_apply_univ, smul_eq_mul, mul_one]

/-- The existing proved absorption estimate applies to this actual tape law. -/
theorem tape_survival_tendsto_zero (p : State) :
    Tendsto (fun n => clockTapeLaw.real {Z | driverRun advance n p Z ≠ absorbed})
      atTop (𝓝 0) := by
  simpa only [tape_nonabsorbed] using survival_tendsto_zero p

/-- Almost-sure finite absorption is transferred to the literal chronological
tape. This licenses an almost-everywhere finite count; it gives no count moment. -/
theorem tape_absorption (p : State) :
    ∀ᵐ Z ∂clockTapeLaw, ∃ n : ℕ, driverRun advance n p Z = absorbed := by
  let E : Set Tape := {Z | ∀ n : ℕ, driverRun advance n p Z ≠ absorbed}
  have hbound (n : ℕ) : clockTapeLaw.real E ≤
      clockTapeLaw.real {Z | driverRun advance n p Z ≠ absorbed} := by
    exact measureReal_mono (μ := clockTapeLaw) (by
      intro Z hZ
      exact hZ n)
  have hzero : clockTapeLaw.real E = 0 :=
    le_antisymm (le_of_tendsto_of_tendsto tendsto_const_nhds (tape_survival_tendsto_zero p)
      (Eventually.of_forall hbound)) measureReal_nonneg
  have hnull : clockTapeLaw E = 0 := by
    rcases (ENNReal.toReal_eq_zero_iff _).mp hzero with h | h
    · exact h
    · exact (measure_ne_top clockTapeLaw E h).elim
  apply ae_iff.mpr
  have heq : {Z : Tape | ¬∃ n : ℕ, driverRun advance n p Z = absorbed} = E := by
    ext Z
    simp only [Set.mem_ofPred_eq, not_exists, E]
  rw [heq]
  exact hnull

end
end Collatz.N04CanonicalTapeLaw
