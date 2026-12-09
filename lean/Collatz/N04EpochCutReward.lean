import Collatz.N04EpochSuccessorCuts
import Collatz.N04EpochRestartLaw

/-!
# Actual successor rewards at each chronological prefix cut

The observed integer state remains inside the cut law. The successor event
is the literal first subsequent epoch of the restarted killed excursion.
No refreshed offset distribution or successor-law premise is assumed.
-/

namespace Collatz.N04EpochCutReward

noncomputable section

open Set MeasureTheory Function
open Collatz.ShortcutPair Collatz.N04ClockMartingale Collatz.N04StoppedFreshTape
open Collatz.N04ExcursionProcess Collatz.N04EpochRestartLaw Collatz.N04StoppedStateLaw
open Collatz.N04EpochSuccessorCuts
open scoped ENNReal Classical

local instance rewardMeasurableState : MeasurableSpace State := ⊤
local instance rewardCountableState : Countable State :=
  Function.Injective.countable (f := fun p : State => (p.level, p.offset)) (by
    intro p q h
    cases p
    cases q
    simpa only [Prod.mk.injEq, State.mk.injEq] using h)

def successorReward (k : ℕ) (f : State → ℝ≥0∞) (w : State × Tape) : ℝ≥0∞ :=
  (epochCut w.1 1 k).indicator (fun W => f (excursionState k w.1 W)) w.2

theorem measurable_successorReward (k : ℕ) (f : State → ℝ≥0∞) :
    Measurable (successorReward k f) := by
  apply measurable_from_prod_countable_right
  intro q
  change Measurable ((epochCut q 1 k).indicator (fun W => f (excursionState k q W)))
  exact ((measurable_from_top (f := f)).comp (measurable_excursionState k q)).indicator
    (measurableSet_epochCut q 1 k)

theorem successorReward_on_current_cut (p : State) (m n k : ℕ) (f : State → ℝ≥0∞)
    (Z : Tape) (hcurrent : Z ∈ epochCut p m n) :
    successorReward k f (excursionState n p Z, shift n Z) =
      (epochCut p (m + 1) (n + k)).indicator
        (fun Y => f (excursionState (n + k) p Y)) Z := by
  by_cases hnext : Z ∈ epochCut p (m + 1) (n + k)
  · have hfuture := (epochCut_successor_shift p m n k Z hcurrent).mp hnext
    simp only [successorReward, Set.indicator_of_mem hfuture,
      Set.indicator_of_mem hnext, excursionState_add]
  · have hfuture : shift n Z ∉ epochCut (excursionState n p Z) 1 k := by
      intro h
      exact hnext ((epochCut_successor_shift p m n k Z hcurrent).mpr h)
    simp only [successorReward, Set.indicator_of_notMem hfuture,
      Set.indicator_of_notMem hnext]

/-- Exact successor payment through the original exposed state and an
unconditioned fresh suffix, at each actual chronological epoch cut. -/
theorem actual_successor_cut_reward (p : State) (m n k : ℕ) (f : State → ℝ≥0∞) :
    (∫⁻ Z in epochCut p m n ∩ epochCut p (m + 1) (n + k),
      f (excursionState (n + k) p Z) ∂clockTapeLaw) =
      ∫⁻ q, (∫⁻ W in epochCut q 1 k, f (excursionState k q W) ∂clockTapeLaw)
        ∂cutStateLaw n (epochCutCylinder p m n) (statePrefix p n) := by
  let C := epochCutCylinder p m n
  let g := statePrefix p n
  let F := successorReward k f
  have hC : MeasurableSet C := measurableSet_epochCutCylinder p m n
  have hF : Measurable F := measurable_successorReward k f
  let : IsFiniteMeasure (cutStateLaw n C g) :=
    (clockTapeLaw.restrict (prefixEvent n C)).isFiniteMeasure_map _
  have hj : Measurable (fun Z : Tape => (prefixState n g Z, shift n Z)) :=
    (measurable_prefixState n g).prodMk (measurable_shift n)
  calc
    _ = ∫⁻ Z in epochCut p m n,
        (epochCut p (m + 1) (n + k)).indicator
          (fun Y => f (excursionState (n + k) p Y)) Z ∂clockTapeLaw := by
      rw [lintegral_indicator (measurableSet_epochCut p (m + 1) (n + k)),
        Measure.restrict_restrict (measurableSet_epochCut p (m + 1) (n + k)),
        Set.inter_comm]
    _ = ∫⁻ Z, F (prefixState n g Z, shift n Z)
        ∂clockTapeLaw.restrict (prefixEvent n C) := by
      rw [show prefixEvent n C = epochCut p m n from (epochCut_eq_prefixEvent p m n).symm]
      apply lintegral_congr_ae
      filter_upwards [self_mem_ae_restrict (μ := clockTapeLaw)
        (measurableSet_epochCut p m n)] with Z hZ
      dsimp only [g, F]
      rw [statePrefix_on_tape]
      exact (successorReward_on_current_cut p m n k f Z hZ).symm
    _ = ∫⁻ w, F w ∂cutJointLaw n C g := by
      exact (lintegral_map hF hj).symm
    _ = ∫⁻ q, (∫⁻ W, F (q, W) ∂clockTapeLaw) ∂cutStateLaw n C g := by
      rw [cutJointLaw_eq_prod n C hC g]
      exact lintegral_prod F hF.aemeasurable
    _ = _ := by
      apply lintegral_congr
      intro q
      exact lintegral_indicator (measurableSet_epochCut q 1 k)
        (fun W => f (excursionState k q W))

end
end Collatz.N04EpochCutReward
