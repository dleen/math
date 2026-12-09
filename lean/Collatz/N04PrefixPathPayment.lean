import Collatz.N04FullPredictablePrefix
import Collatz.N04ActualClockPayments

/-!
# Actual finite epoch scores are paid by their chronological prefixes

The comparison uses the literal pre-step count. A finite epoch is assigned
its unique count index, so every finite high score is paid by its existing
cut term. No complete arrival law or future-conditioned lifetime is supplied.
-/

namespace Collatz.N04PrefixPathPayment

noncomputable section

open Set MeasureTheory
open Collatz.ShortcutPair Collatz.N04ClockMartingale
open Collatz.N04ClockControl Collatz.N04ExcursionProcess Collatz.N04EpochExtraction
open Collatz.N04EpochLevelLaw
open Collatz.N04DirectionExtraction Collatz.N04DeparturePayloads
open Collatz.N04StoppedFreshTape Collatz.N04ActualClockEndpoints
open Collatz.N04ActualClockPayments Collatz.N04FullPredictablePrefix
open scoped BigOperators ENNReal Classical

def finiteEpochTimes (p : State) (N : ℕ) (Z : Tape) : Finset ℕ :=
  (Finset.range N).filter (fun r => integerEpoch (excursionState r p Z))

theorem finiteEpoch_index_lt (p : State) (N r : ℕ) (Z : Tape)
    (hr : r ∈ finiteEpochTimes p N Z) : epochCount r p Z < epochCount N p Z := by
  have hmem := Finset.mem_filter.mp hr
  have hrN := Finset.mem_range.mp hmem.1
  have hi : epochIndicator (excursionState r p Z) = 1 := ite_eq_left hmem.2
  have hc := epochCount_mono p Z (show r + 1 ≤ N by omega)
  change epochCount (r + 1) p Z ≤ epochCount N p Z at hc
  rw [epochCount_succ, hi] at hc
  omega

theorem finiteEpoch_index_injective (p : State) (N : ℕ) (Z : Tape) :
    Set.InjOn (fun r => epochCount r p Z) (finiteEpochTimes p N Z : Set ℕ) := by
  intro r hr s hs heq
  by_contra hne
  have hcutr : Z ∈ epochCut p (epochCount r p Z) r :=
    ⟨(Finset.mem_filter.mp hr).2, rfl⟩
  have hcuts : Z ∈ epochCut p (epochCount r p Z) s :=
    ⟨(Finset.mem_filter.mp hs).2, heq.symm⟩
  exact Set.disjoint_left.mp (epochCut_pairwise_disjoint p (epochCount r p Z) hne)
    hcutr hcuts

/-- Every finite epoch score is one of the actual count-indexed cut terms. -/
theorem finiteEpoch_score_paid (k L : ℕ) (p : State) (N r : ℕ) (Z : Tape)
    (hr : r ∈ finiteEpochTimes p N Z) :
    fullScore k L (excursionState r p Z) ≤ fullEpochScore k L p (epochCount r p Z) Z := by
  have hcut : Z ∈ epochCut p (epochCount r p Z) r :=
    ⟨(Finset.mem_filter.mp hr).2, rfl⟩
  have ht := le_tsum (f := fun j : ℕ => (epochCut p (epochCount r p Z) j).indicator
    (fun W => fullScore k L (excursionState j p W)) Z) r
  rw [Set.indicator_of_mem hcut] at ht
  exact ht

/-- Finite chronological scores are bounded by the actual nonnegative
prefix at their actual count, even before a return time is selected. -/
theorem finite_epoch_score_prefix_le (k L : ℕ) (p : State) (N : ℕ) (Z : Tape) :
    (∑ r ∈ Finset.range N, if integerEpoch (excursionState r p Z) then
      fullScore k L (excursionState r p Z) else 0) ≤
      fullPredictablePrefix k L p (epochCount N p Z) Z := by
  rw [← Finset.sum_filter]
  change (∑ r ∈ finiteEpochTimes p N Z, fullScore k L (excursionState r p Z)) ≤ _
  have hi := finiteEpoch_index_injective p N Z
  have hsub : (finiteEpochTimes p N Z).image (fun r => epochCount r p Z) ⊆
      Finset.range (epochCount N p Z) := by
    intro v hv
    obtain ⟨r, hr, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_range.mpr (finiteEpoch_index_lt p N r Z hr)
  calc
    _ ≤ ∑ r ∈ finiteEpochTimes p N Z, fullEpochScore k L p (epochCount r p Z) Z :=
      Finset.sum_le_sum (fun r hr => finiteEpoch_score_paid k L p N r Z hr)
    _ = ∑ v ∈ (finiteEpochTimes p N Z).image (fun r => epochCount r p Z),
        fullEpochScore k L p v Z :=
      (Finset.sum_image (f := fun v => fullEpochScore k L p v Z) hi).symm
    _ ≤ ∑ v ∈ Finset.range (epochCount N p Z), fullEpochScore k L p v Z :=
      Finset.sum_le_sum_of_subset hsub
    _ = _ := rfl

theorem highReward_score_le (k L : ℕ) (p : State) :
    ENNReal.ofReal |highCesaroReward k L p| ≤ if integerEpoch p then fullScore k L p else 0 := by
  by_cases hp : integerEpoch p ∧ 2 * L < epochIndex p
  · have hs : 4 * L + 1 < p.level := by
      have ho := ((integerEpoch_iff p).mp hp.1).1
      have hform : p.level = 2 * epochIndex p + 1 := by unfold epochIndex; omega
      omega
    rw [highCesaroReward, ite_eq_left hp, ite_eq_left hp.1, fullScore, ite_eq_left hs]
  · rw [highCesaroReward, ite_eq_right hp, abs_zero, ENNReal.ofReal_zero]
    exact bot_le

theorem high_prefix_abs_paid (k L : ℕ) (p : State) (N : ℕ) (Z : Tape) :
    ENNReal.ofReal |pathCount (highCesaroReward k L) N p Z| ≤
      fullPredictablePrefix k L p (epochCount N p Z) Z := by
  rw [pathCount_eq_sum]
  have ha := ENNReal.ofReal_le_ofReal
    (Finset.abs_sum_le_sum_abs (s := Finset.range N)
      (f := fun r => highCesaroReward k L (excursionState r p Z)))
  rw [ENNReal.ofReal_sum_of_nonneg (fun r _ => abs_nonneg _)] at ha
  exact ha.trans ((Finset.sum_le_sum (fun r _ =>
    highReward_score_le k L (excursionState r p Z))).trans
      (finite_epoch_score_prefix_le k L p N Z))

theorem rawSum_eq_positive_prefix (f : State → ℝ)
    (hf : ∀ p, p.level = 0 → f p = 0) (x : OddOffset) (W : Tape) (hret : returns x W) :
    rawSum f x W (firstReturn (x, W)) =
      pathCount f (firstReturn (x, W) - 1) (start x W) (shift 1 W) := by
  have hr := firstReturn_ge_two x W hret
  have hR : firstReturn (x, W) = (firstReturn (x, W) - 1) + 1 := by omega
  unfold rawSum
  rw [hR, Finset.sum_range_succ']
  change (∑ r ∈ Finset.range (firstReturn (x, W) - 1), f (rawFutureState x (r + 1) W)) +
    f ⟨0, (x : ℤ)⟩ = _
  rw [hf _ rfl, add_zero, pathCount_eq_sum]
  apply Finset.sum_congr rfl
  intro r hrmem
  rw [excursionState_before_firstReturn x W r (by
    have := Finset.mem_range.mp hrmem; omega)]

/-- The actual complete high payment is paid by the unconditioned suffix
prefix at its genuine epoch total. Initial state and signed offset are literal. -/
theorem complete_high_payment_prefix_le (k L : ℕ) (x : OddOffset) (W : Tape)
    (hret : returns x W) :
    ENNReal.ofReal |highPayment k L x W| ≤
      fullPredictablePrefix k L (start x W) (T x W) (shift 1 W) := by
  have hz (p : State) (hp : p.level = 0) : highCesaroReward k L p = 0 := by
    have he : ¬ integerEpoch p := by rw [integerEpoch_iff]; simp [hp]
    simp [highCesaroReward, he]
  unfold highPayment
  rw [rawSum_eq_positive_prefix _ hz x W hret, T_eq_actual_epochs x W hret]
  exact high_prefix_abs_paid k L _ _ _

end
end Collatz.N04PrefixPathPayment
