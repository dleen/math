import Collatz.N04PrefixPathPayment
import Collatz.N04ValuationTailRareLimit

/-!
# The actual physical cap error is paid by the centered valuation profile

The profile mean is multiplied by the actual epoch total T, including the
killing epoch. Its centered remainder is the previously constructed complete
raw reward. The cap and count laws are unchanged.
-/

namespace Collatz.N04CapClockPayment

noncomputable section

open Set MeasureTheory
open Collatz.ShortcutPair Collatz.N04ClockMartingale Collatz.N04ExcursionProcess
open Collatz.N04EpochExtraction Collatz.N04EpochLevelLaw Collatz.N04ClockControl
open Collatz.N04ActualClockEndpoints Collatz.N04ActualClockPayments
open Collatz.N04EvenClockControl
open Collatz.N04DeparturePayloads Collatz.N04DirectionExtraction
open Collatz.N04PrefixPathPayment Collatz.N04ValuationTailControl
open Collatz.N04ValuationTailProfile Collatz.N04ValuationTailConcentration
open scoped BigOperators Classical

def interiorCountReward (p : State) : ℝ := if integerEpoch p ∧ 1 < p.level then 1 else 0

theorem interiorCountReward_le_epoch (p : State) :
    interiorCountReward p ≤ (evenEntryCount p : ℝ) := by
  rw [evenEntryCount_eq_epochIndicator]
  by_cases he : integerEpoch p
  · by_cases hp : 1 < p.level <;> simp [interiorCountReward, epochIndicator, he, hp]
  · simp [interiorCountReward, epochIndicator, he]

theorem rawSum_interiorCount_le_T (x : OddOffset) (W : Tape) :
    rawSum interiorCountReward x W (firstReturn (x, W)) ≤ (T x W : ℝ) := by
  change (∑ r ∈ Finset.range (firstReturn (x, W)), interiorCountReward (rawFutureState x r W)) ≤ _
  have heq : (T x W : ℝ) = ∑ r ∈ Finset.range (firstReturn (x, W)),
      (evenEntryCount (rawFutureState x r W) : ℝ) := by
    simp only [T, rawCount, Nat.cast_sum]
  rw [heq]
  exact Finset.sum_le_sum (fun r _ => interiorCountReward_le_epoch _)

theorem actual_profile_pointwise (k : ℕ) (p : State) :
    (if integerEpoch p then tailProfile k (epochIndex p) else 0) =
      tailReward k p + tailMean k * interiorCountReward p := by
  by_cases he : integerEpoch p
  · by_cases hp : 1 < p.level
    · simp only [he, hp, tailReward, interiorReward, interiorCountReward, and_self, ite_true,
        epochIndex]
      ring
    · have ho := ((integerEpoch_iff p).mp he).1
      have hs : p.level = 1 := by omega
      have hJ : epochIndex p = 0 := by simp [epochIndex, hs]
      simp [he, hp, hJ, tailReward, interiorReward, interiorCountReward, tailProfile]
  · simp [he, tailReward, interiorReward, interiorCountReward]

theorem rawSum_tailReward_complete (k : ℕ) (x : OddOffset) (W : Tape) (hret : returns x W) :
    rawSum (tailReward k) x W (firstReturn (x, W)) = completedReward (tailReward k) x W := by
  have hz (p : State) (hp : p.level = 0) : tailReward k p = 0 := by
    have he : ¬ integerEpoch p := by rw [integerEpoch_iff]; simp [hp]
    simp [tailReward, interiorReward, he]
  rw [rawSum_eq_positive_prefix _ hz x W hret]
  rfl

/-- Exact actual cap error payment, preserving the complete centered
profile and its deterministic positive mean contribution. -/
theorem actual_cap_centered_payment (k : ℕ) (x : OddOffset) (W : Tape) (hret : returns x W) :
    |capPayment k x W| ≤ |completedReward (tailReward k) x W| + tailMean k * (T x W : ℝ) := by
  have hcap := actual_cap_payment_bound k x W
  have heq : rawSum (fun p => if integerEpoch p then tailProfile k (epochIndex p) else 0)
      x W (firstReturn (x, W)) = completedReward (tailReward k) x W +
        tailMean k * rawSum interiorCountReward x W (firstReturn (x, W)) := by
    unfold rawSum
    simp_rw [actual_profile_pointwise]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum]
    change rawSum (tailReward k) x W (firstReturn (x, W)) +
      tailMean k * rawSum interiorCountReward x W (firstReturn (x, W)) = _
    rw [rawSum_tailReward_complete k x W hret]
    rfl
  rw [heq] at hcap
  have hm := mul_le_mul_of_nonneg_left (rawSum_interiorCount_le_T x W)
    (by unfold tailMean layerMean; positivity : 0 ≤ tailMean k)
  linarith [le_abs_self (completedReward (tailReward k) x W)]

end
end Collatz.N04CapClockPayment
