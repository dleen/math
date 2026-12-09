import Collatz.N04EpochCutReward
import Collatz.N04EpochTransition

/-!
# Consecutive actual epoch laws

Countable nonnegative reward sums are partitioned by the literal predecessor
cut and reindexed by its strictly positive raw-time gap. Prefix/future
factorization then integrates the restarted first-positive-epoch law over the
observed integer state law. Missing arrival mass is retained throughout.
-/

namespace Collatz.N04ConsecutiveEpochLaw

noncomputable section

open Set MeasureTheory ProbabilityTheory Function
open Collatz.ShortcutPair Collatz.N04ClockMartingale Collatz.N04StoppedFreshTape
open Collatz.N04ExcursionProcess Collatz.N04EpochRestartLaw Collatz.N04StoppedStateLaw
open Collatz.N04EpochSuccessorCuts Collatz.N04EpochCutReward
open Collatz.N04RawCompact
open scoped ENNReal ProbabilityTheory BigOperators Classical

local instance consecutiveMeasurableState : MeasurableSpace State := ⊤
local instance consecutiveMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance consecutiveBorelZ2 : BorelSpace Z2 := ⟨rfl⟩

def cutReward (p : State) (v t : ℕ) (f : State → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ Z in epochCut p v t, f (excursionState t p Z) ∂clockTapeLaw

def intersectionReward (p : State) (v n t : ℕ) (f : State → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ Z in epochCut p v n ∩ epochCut p (v + 1) t,
    f (excursionState t p Z) ∂clockTapeLaw

theorem epochStateLaw_lintegral (p : State) (v : ℕ) (f : State → ℝ≥0∞) :
    (∫⁻ q, f q ∂epochStateLaw p v) = ∑' t, cutReward p v t f := by
  rw [epochStateLaw_eq_sum, lintegral_sum_measure]
  apply tsum_congr
  intro t
  exact lintegral_map (measurable_from_top (f := f)) (measurable_excursionState t p)

/-- The successor's predecessor partition loses no arriving path. -/
theorem successor_cut_partition (p : State) (v t : ℕ) :
    epochCut p (v + 1) t = ⋃ n, epochCut p v n ∩ epochCut p (v + 1) t := by
  ext Z
  constructor
  · intro hnext
    have horiginal := hnext
    rw [epochCut_successor_union] at hnext
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq] at hnext
    obtain ⟨n, _hn, hcurrent, _hfuture⟩ := hnext
    exact Set.mem_iUnion.mpr ⟨n, hcurrent, horiginal⟩
  · intro h
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
    exact hn.2

theorem cutReward_successor_partition (p : State) (v t : ℕ) (f : State → ℝ≥0∞) :
    cutReward p (v + 1) t f = ∑' n, intersectionReward p v n t f := by
  unfold cutReward intersectionReward
  conv_lhs => rw [successor_cut_partition]
  apply lintegral_iUnion
  · intro n
    exact (measurableSet_epochCut p v n).inter (measurableSet_epochCut p (v + 1) t)
  · intro n n' hne
    exact (epochCut_pairwise_disjoint p v hne).mono Set.inter_subset_left Set.inter_subset_left

theorem predecessor_intersection_empty (p : State) (v n t : ℕ) (htn : t ≤ n) :
    epochCut p v n ∩ epochCut p (v + 1) t = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  intro Z hZ
  have hc := epochCount_mono p Z htn
  change epochCount t p Z ≤ epochCount n p Z at hc
  rw [hZ.2.2, hZ.1.2] at hc
  omega

theorem intersectionReward_zero (p : State) (v n t : ℕ) (f : State → ℝ≥0∞)
    (htn : t ≤ n) : intersectionReward p v n t f = 0 := by
  rw [intersectionReward, predecessor_intersection_empty p v n t htn]
  simp only [Measure.restrict_empty, lintegral_zero_measure]

/-- Positive-gap reindexing of nonnegative countable sums. Zero and reversed
chronological gaps vanish, rather than being deleted by a conditioning law. -/
theorem tsum_positive_gaps (g : ℕ → ℕ → ℝ≥0∞)
    (hzero : ∀ n t, t ≤ n → g n t = 0) :
    (∑' t, ∑' n, g n t) = ∑' n, ∑' k, g n (n + (k + 1)) := by
  rw [tsum_comm]
  apply tsum_congr
  intro n
  have hprefix : (∑ t ∈ Finset.range (n + 1), g n t) = 0 := by
    apply Finset.sum_eq_zero
    intro t ht
    exact hzero n t (by have := Finset.mem_range.mp ht; omega)
  have hsplit := Summable.sum_add_tsum_nat_add' (f := g n) (k := n + 1) CompleteLattice.summable
  rw [hprefix, zero_add] at hsplit
  calc
    (∑' t, g n t) = ∑' k, g n (k + (n + 1)) := hsplit.symm
    _ = ∑' k, g n (n + (k + 1)) := by
      apply tsum_congr
      intro k
      rw [show k + (n + 1) = n + (k + 1) by omega]

theorem cutReward_first_zero (q : State) (f : State → ℝ≥0∞) : cutReward q 1 0 f = 0 := by
  have he : epochCut q 1 0 = ∅ := by
    ext Z
    simp [epochCut]
  rw [cutReward, he]
  simp only [Measure.restrict_empty, lintegral_zero_measure]

theorem first_positive_reward_sum (q : State) (f : State → ℝ≥0∞) :
    (∑' k, cutReward q 1 (k + 1) f) = ∫⁻ y, f y ∂epochStateLaw q 1 := by
  rw [epochStateLaw_lintegral]
  have h := tsum_eq_zero_add' (f := fun k => cutReward q 1 k f) CompleteLattice.summable
  rw [cutReward_first_zero, zero_add] at h
  exact h.symm

theorem epochStateLaw_eq_cutState_sum (p : State) (v : ℕ) :
    epochStateLaw p v = Measure.sum
      (fun n => cutStateLaw n (epochCutCylinder p v n) (statePrefix p n)) := rfl

/-- Actual state-dependent consecutive-epoch recurrence, first on arbitrary
nonnegative rewards. The law at the current epoch need not have mass one. -/
theorem actual_epoch_successor_lintegral (p : State) (v : ℕ) (f : State → ℝ≥0∞) :
    (∫⁻ y, f y ∂epochStateLaw p (v + 1)) =
      ∫⁻ q, (∫⁻ y, f y ∂epochStateLaw q 1) ∂epochStateLaw p v := by
  calc
    (∫⁻ y, f y ∂epochStateLaw p (v + 1)) = ∑' t, cutReward p (v + 1) t f :=
      epochStateLaw_lintegral p (v + 1) f
    _ = ∑' t, ∑' n, intersectionReward p v n t f := by
      apply tsum_congr
      intro t
      exact cutReward_successor_partition p v t f
    _ = ∑' n, ∑' k, intersectionReward p v n (n + (k + 1)) f :=
      tsum_positive_gaps _ (fun n t ht => intersectionReward_zero p v n t f ht)
    _ = ∑' n, ∑' k, ∫⁻ q, cutReward q 1 (k + 1) f
        ∂cutStateLaw n (epochCutCylinder p v n) (statePrefix p n) := by
      apply tsum_congr
      intro n
      apply tsum_congr
      intro k
      exact actual_successor_cut_reward p v n (k + 1) f
    _ = ∑' n, ∫⁻ q, (∑' k, cutReward q 1 (k + 1) f)
        ∂cutStateLaw n (epochCutCylinder p v n) (statePrefix p n) := by
      apply tsum_congr
      intro n
      exact (lintegral_tsum (fun k =>
        (measurable_from_top (f := fun q => cutReward q 1 (k + 1) f)).aemeasurable)).symm
    _ = ∑' n, ∫⁻ q, (∫⁻ y, f y ∂epochStateLaw q 1)
        ∂cutStateLaw n (epochCutCylinder p v n) (statePrefix p n) := by
      apply tsum_congr
      intro n
      apply lintegral_congr
      intro q
      exact first_positive_reward_sum q f
    _ = ∫⁻ q, (∫⁻ y, f y ∂epochStateLaw q 1) ∂epochStateLaw p v := by
      rw [epochStateLaw_eq_cutState_sum, lintegral_sum_measure]

/-- The actual first positive epoch kernel. Its values may be subprobability
laws; no Markov or independent-state premise is attached to this definition. -/
def actualNextEpochKernel : Kernel State State where
  toFun q := epochStateLaw q 1
  measurable' := measurable_from_top

theorem actual_epoch_successor_measure (p : State) (v : ℕ) :
    epochStateLaw p (v + 1) = actualNextEpochKernel ∘ₘ epochStateLaw p v := by
  apply Measure.ext
  intro A hA
  rw [Measure.bind_apply hA actualNextEpochKernel.aemeasurable]
  have h := actual_epoch_successor_lintegral p v (A.indicator (fun _ => 1))
  simp_rw [lintegral_indicator_const hA, one_mul] at h
  exact h

/-- The compact epoch-coordinate law is the pushforward of the same actual
consecutive-state recurrence, with its original offset distribution retained. -/
theorem actual_epoch_successor_chart (p : State) (v : ℕ) :
    epochLaw p (v + 1) =
      (actualNextEpochKernel.map epochCoordinate) ∘ₘ epochStateLaw p v := by
  rw [← map_epochCoordinate_epochStateLaw, actual_epoch_successor_measure,
    Measure.map_comp _ _ (measurable_from_top (f := epochCoordinate))]

theorem actual_epoch_successor_chart_lintegral (p : State) (v : ℕ)
    (f : RawState → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ z, f z ∂epochLaw p (v + 1)) =
      ∫⁻ q, (∫⁻ z, f z ∂epochLaw q 1) ∂epochStateLaw p v := by
  rw [← map_epochCoordinate_epochStateLaw,
    lintegral_map hf (measurable_from_top (f := epochCoordinate))]
  rw [actual_epoch_successor_lintegral]
  apply lintegral_congr
  intro q
  rw [← map_epochCoordinate_epochStateLaw,
    lintegral_map hf (measurable_from_top (f := epochCoordinate))]

/-- Exact ordinary level marginal recurrence, retaining the observed offset
inside its next-epoch law. Closing the two-direction row is a separate
point-start first-return identification, not a premise of this statement. -/
theorem actual_epoch_successor_level_lintegral (p : State) (v : ℕ)
    (g : ℕ → ℝ≥0∞) :
    (∫⁻ y, g ((y.level - 1) / 2) ∂epochStateLaw p (v + 1)) =
      ∫⁻ q, (∫⁻ y, g ((y.level - 1) / 2) ∂epochStateLaw q 1) ∂epochStateLaw p v :=
  actual_epoch_successor_lintegral p v (fun y => g ((y.level - 1) / 2))

end
end Collatz.N04ConsecutiveEpochLaw
