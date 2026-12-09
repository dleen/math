import Collatz.N04EpochResolvent
import Collatz.N04RawPoissonMartingale

/-!
# Literal capped epoch-bias payment through its actual raw resolvent

The resolvent is constructed from the killed integer return law. The raw
martingale and its direction cap are the existing literal fair driver.
The missing full Cesaro typicality estimate is not supplied here.
-/

namespace Collatz.N04ActualBiasMartingale

noncomputable section

open Set MeasureTheory
open Collatz.ShortcutPair Collatz.N04ClockMartingale
open Collatz.N04ClockControl Collatz.N04ExcursionProcess
open Collatz.N04EpochResolvent Collatz.N04RawPoissonMartingale
open Collatz.N04DirectionExtraction Collatz.N04SmallWalkBudget
open scoped NNReal ENNReal Classical

def actualBiasDifference (k L : ℕ) (p : State) : ℝ :=
  if integerEpoch p then cappedEpochBias k p - epochCesaro (cappedEpochBias k) L p else 0

theorem actualBiasDifference_eq_rawDrift (k L : ℕ) (p : State) :
    actualBiasDifference k L p = positivePoissonDrift (rawPotential (cappedEpochBias k) L) p := by
  have hr := actual_capped_bias_raw_poisson k L p
  by_cases hp : p.level = 0
  · have he : ¬ integerEpoch p := by
      rw [Collatz.N04EpochExtraction.integerEpoch_iff]
      simp [hp]
    simp [actualBiasDifference, positivePoissonDrift, hp, he]
  · simp only [actualBiasDifference, positivePoissonDrift, hp, ite_false]
    have ha : Binary.avg excursionStep (rawPotential (cappedEpochBias k) L) p =
        Binary.avg advance (rawPotential (cappedEpochBias k) L) p := by
      simp only [Binary.avg, excursionStep, hp, ite_false]
    rw [ha] at hr
    exact hr.symm

/-- The complete raw prefix of actual lagged bias differs from a literal
martingale by at most its bounded endpoint potential. -/
theorem actualBiasDifference_prefix_bound (k lag cap n : ℕ) (p : State) (W : Tape)
    (hc : directionCount n p W < cap) :
    |pathCount (actualBiasDifference k lag) n p W| ≤
      |poissonClock (rawPotential (cappedEpochBias k) lag) cap p n W| +
        4 * (lag : ℝ) * ((k : ℝ) + 1) := by
  have heq : actualBiasDifference k lag =
      positivePoissonDrift (rawPotential (cappedEpochBias k) lag) :=
    funext (actualBiasDifference_eq_rawDrift k lag)
  rw [heq, ← cappedPoissonSum_eq_pathCount _ n cap p W hc]
  have h := cappedPoissonSum_abs_le (actual_capped_bias_potential_bound k lag) cap p n W
  convert h using 1; ring

/-- All raw prefix endpoints before the cap are paid together. The only
potential used is the actual bounded epoch resolvent, with no Q supplier. -/
theorem actualBiasDifference_squared_maximal (k lag cap : ℕ) (p : State) (eps : ℝ≥0) :
    (eps ^ 2) * clockTapeLaw
      {W | ∃ n, directionCount n p W < cap ∧
        (eps : ℝ) + 4 * (lag : ℝ) * ((k : ℝ) + 1) ≤
          |pathCount (actualBiasDifference k lag) n p W|} ≤
    ENNReal.ofReal (4 * (2 * (lag : ℝ) * ((k : ℝ) + 1)) ^ 2 *
      (payment p + 20 * walkBudget cap p.level)) := by
  have hm := poissonClock_squared_maximal_all_raw
    (by positivity : 0 ≤ 2 * (lag : ℝ) * ((k : ℝ) + 1))
    (actual_capped_bias_potential_bound k lag) cap p eps
  have hs : {W | ∃ n, directionCount n p W < cap ∧
        (eps : ℝ) + 4 * (lag : ℝ) * ((k : ℝ) + 1) ≤
          |pathCount (actualBiasDifference k lag) n p W|} ⊆
      {W | ∃ n, (eps : ℝ) ≤
        |poissonClock (rawPotential (cappedEpochBias k) lag) cap p n W|} := by
    rintro W ⟨n, hc, hW⟩
    refine ⟨n, ?_⟩
    have hb := actualBiasDifference_prefix_bound k lag cap n p W hc
    linarith
  exact (mul_le_mul_of_nonneg_left (measure_mono hs)
    (by positivity : 0 ≤ (eps ^ 2 : ℝ≥0∞))).trans hm

end
end Collatz.N04ActualBiasMartingale
