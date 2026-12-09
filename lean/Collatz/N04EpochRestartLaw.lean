import Collatz.N04ExcursionProcess
import Collatz.N04StoppedStateLaw

/-! Actual epoch states restart with a fresh fair driver. The joint law is
constructed from the chronological excursion cuts; failed arrival retains
its missing mass. Future rewards may depend on the observed integer state. -/

namespace Collatz.N04EpochRestartLaw

noncomputable section

open Set MeasureTheory Function
open Collatz.ShortcutPair Collatz.N04ClockMartingale
open Collatz.N04StoppedFreshTape Collatz.N04StoppedStateLaw Collatz.N04ExcursionProcess
open Collatz.N04RawCompact
open scoped ENNReal ProbabilityTheory

local instance restartMeasurableState : MeasurableSpace State := ⊤
local instance restartMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance restartBorelZ2 : BorelSpace Z2 := ⟨rfl⟩

def statePrefix (p : State) (n : ℕ) (w : Fin n → Bool) : State :=
  excursionState n p (extendPrefix n w)

theorem statePrefix_on_tape (p : State) (n : ℕ) (Z : Tape) :
    prefixState n (statePrefix p n) Z = excursionState n p Z := by
  apply excursionState_prefix
  intro i hi
  simp only [extendPrefix, dite_eq_left hi, tapePrefix]

def epochStateLaw (p : State) (m : ℕ) : Measure State :=
  stoppedStateLaw (epochCutCylinder p m) (statePrefix p)

def epochStateFutureLaw (p : State) (m : ℕ) : Measure (State × Tape) :=
  stoppedJointLaw (epochCutCylinder p m) (statePrefix p)

theorem epochStateFutureLaw_eq_prod (p : State) (m : ℕ) :
    epochStateFutureLaw p m = (epochStateLaw p m).prod clockTapeLaw :=
  stoppedJointLaw_eq_prod _ (measurableSet_epochCutCylinder p m) _

theorem epochStateLaw_eq_sum (p : State) (m : ℕ) :
    epochStateLaw p m = Measure.sum (fun n => Measure.map (excursionState n p)
      (clockTapeLaw.restrict (epochCut p m n))) := by
  unfold epochStateLaw stoppedStateLaw cutStateLaw
  congr 1
  funext n
  rw [← epochCut_eq_prefixEvent]
  congr 1
  funext Z
  exact statePrefix_on_tape p n Z

theorem epochStateFutureLaw_eq_sum (p : State) (m : ℕ) :
    epochStateFutureLaw p m = Measure.sum (fun n =>
      Measure.map (fun Z => (excursionState n p Z, shift n Z))
        (clockTapeLaw.restrict (epochCut p m n))) := by
  unfold epochStateFutureLaw stoppedJointLaw cutJointLaw
  congr 1
  funext n
  rw [← epochCut_eq_prefixEvent]
  congr 1
  funext Z
  rw [statePrefix_on_tape]

theorem epochStateLaw_mass (p : State) (m : ℕ) :
    epochStateLaw p m univ = clockTapeLaw (⋃ n, epochCut p m n) := by
  have hd : Pairwise (Disjoint on fun n => prefixEvent n (epochCutCylinder p m n)) := by
    simpa only [← epochCut_eq_prefixEvent] using epochCut_pairwise_disjoint p m
  have h := stoppedStateLaw_mass (epochCutCylinder p m) (statePrefix p)
    (measurableSet_epochCutCylinder p m) hd
  simpa only [epochStateLaw, ← epochCut_eq_prefixEvent] using h

theorem map_epochCoordinate_epochStateLaw (p : State) (m : ℕ) :
    Measure.map epochCoordinate (epochStateLaw p m) = epochLaw p m := by
  have hc : Measurable epochCoordinate := measurable_from_top
  rw [epochStateLaw_eq_sum, Measure.map_sum hc.aemeasurable]
  unfold epochLaw
  congr 1
  funext n
  rw [Measure.map_map hc (measurable_excursionState n p)]
  rfl

/-- Conditional future rewards at actual epochs are integrated over their
actual possibly defective integer state law. -/
theorem lintegral_epoch_future (p : State) (m : ℕ)
    (F : State × Tape → ℝ≥0∞) (hF : Measurable F) :
    (∫⁻ w, F w ∂epochStateFutureLaw p m) =
      ∫⁻ q, (∫⁻ Z, F (q, Z) ∂clockTapeLaw) ∂epochStateLaw p m :=
  lintegral_stoppedJointLaw _ _ (measurableSet_epochCutCylinder p m) F hF

end
end Collatz.N04EpochRestartLaw
