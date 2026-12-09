import Collatz.N04ActualBiasMartingale
import Collatz.N04ActualClockEndpoints

/-! Complete actual excursion lag-bias payment. The first raw bit is split
under its original fair law, then the existing all-raw bound is applied to
each actual postdeparture state. No future-conditioned holding law enters. -/

namespace Collatz.N04ActualLagPayment

noncomputable section

open Set MeasureTheory
open Collatz.ShortcutPair Collatz.N04ClockMartingale Collatz.N04StoppedFreshTape
open Collatz.N04ExcursionProcess Collatz.N04EpochExtraction
open Collatz.N04DeparturePayloads Collatz.N04DirectionExtraction
open Collatz.N04EpochResolvent Collatz.N04RawPoissonMartingale
open Collatz.N04SmallWalkBudget Collatz.N04ActualBiasMartingale
open Collatz.N04ActualClockEndpoints
open scoped BigOperators NNReal ENNReal Classical

/-- Complete chronological excursion sum, including the killing epoch. -/
def lagBias (k L : ℕ) (x : OddOffset) (W : Tape) : ℝ :=
  rawSum (actualBiasDifference k L) x W (firstReturn (x, W))

theorem lagBias_eq_complete_prefix (k L : ℕ) (x : OddOffset) (W : Tape)
    (hret : returns x W) :
    lagBias k L x W = pathCount (actualBiasDifference k L)
      (firstReturn (x, W) - 1) (start x W) (shift 1 W) := by
  have hr := firstReturn_ge_two x W hret
  have hR : firstReturn (x, W) = (firstReturn (x, W) - 1) + 1 := by omega
  unfold lagBias rawSum
  rw [hR, Finset.sum_range_succ']
  have hz : actualBiasDifference k L (⟨0, (x : ℤ)⟩ : State) = 0 := by
    have he : ¬integerEpoch (⟨0, (x : ℤ)⟩ : State) := by rw [integerEpoch_iff]; simp
    simp [actualBiasDifference, he]
  change (∑ r ∈ Finset.range (firstReturn (x, W) - 1),
    actualBiasDifference k L (rawFutureState x (r + 1) W)) +
      actualBiasDifference k L ⟨0, (x : ℤ)⟩ = _
  rw [hz, add_zero, pathCount_eq_sum]
  apply Finset.sum_congr rfl
  intro r hrmem
  rw [excursionState_before_firstReturn x W r (by
    have := Finset.mem_range.mp hrmem; omega)]

/-- The actual epoch deadline T<m implies the raw direction cap K<2m. -/
theorem complete_direction_cap (m : ℕ) (x : OddOffset) (W : Tape)
    (hret : returns x W) (hm : T x W < m) :
    directionCount (firstReturn (x, W) - 1) (start x W) (shift 1 W) < 2 * m := by
  have hn := K_add_one_eq_two_T x W hret
  change K x W < 2 * m
  omega

theorem lagBias_complete_bound (k L m : ℕ) (x : OddOffset) (W : Tape)
    (hret : returns x W) (hm : T x W < m) :
    |lagBias k L x W| ≤
      |poissonClock (rawPotential (cappedEpochBias k) L) (2 * m)
        (start x W) (firstReturn (x, W) - 1) (shift 1 W)| +
      4 * (L : ℝ) * ((k : ℝ) + 1) := by
  rw [lagBias_eq_complete_prefix k L x W hret]
  exact actualBiasDifference_prefix_bound k L (2 * m) _ _ _
    (complete_direction_cap m x W hret hm)

def prefixBad (k L cap : ℕ) (eps : ℝ≥0) (p : State) : Set Tape :=
  {Z | ∃ n, directionCount n p Z < cap ∧
    (eps : ℝ) + 4 * (L : ℝ) * ((k : ℝ) + 1) ≤
      |pathCount (actualBiasDifference k L) n p Z|}

theorem measurableSet_prefixBad (k L cap : ℕ) (eps : ℝ≥0) (p : State) :
    MeasurableSet (prefixBad k L cap eps p) := by
  have heq : prefixBad k L cap eps p = ⋃ n : ℕ,
      {Z | directionCount n p Z < cap ∧
        (eps : ℝ) + 4 * (L : ℝ) * ((k : ℝ) + 1) ≤
          |pathCount (actualBiasDifference k L) n p Z|} := by
    ext Z
    simp only [prefixBad, Set.mem_ofPred_eq, Set.mem_iUnion]
  rw [heq]
  apply MeasurableSet.iUnion
  intro n
  exact (measurableSet_lt (measurable_directionCount n p) measurable_const).inter
    (measurableSet_le measurable_const
      (measurable_pathCount (actualBiasDifference k L) n p).abs)

def lagBad (k L m : ℕ) (eps : ℝ≥0) (x : OddOffset) : Set Tape :=
  {W | returns x W ∧ T x W < m ∧
    (eps : ℝ) + 4 * (L : ℝ) * ((k : ℝ) + 1) ≤ |lagBias k L x W|}

theorem lagBad_subset_firstbit (k L m : ℕ) (eps : ℝ≥0) (x : OddOffset) :
    lagBad k L m eps x ⊆
      (bitEvent false ∩ shift 1 ⁻¹' prefixBad k L (2 * m) eps (advance ⟨0, (x : ℤ)⟩ false)) ∪
      (bitEvent true ∩ shift 1 ⁻¹' prefixBad k L (2 * m) eps (advance ⟨0, (x : ℤ)⟩ true)) := by
  rintro W ⟨hret, hcap, hbad⟩
  have he : shift 1 W ∈ prefixBad k L (2 * m) eps (start x W) := by
    refine ⟨firstReturn (x, W) - 1, complete_direction_cap m x W hret hcap, ?_⟩
    rwa [← lagBias_eq_complete_prefix k L x W hret]
  cases hb : W 0
  · refine Or.inl ⟨hb, ?_⟩
    change shift 1 W ∈ prefixBad k L (2 * m) eps (advance ⟨0, (x : ℤ)⟩ false)
    simpa only [start, hb] using he
  · refine Or.inr ⟨hb, ?_⟩
    change shift 1 W ∈ prefixBad k L (2 * m) eps (advance ⟨0, (x : ℤ)⟩ true)
    simpa only [start, hb] using he

/-- The chronological first-bit event has exactly its fair half future law. -/
theorem firstbit_future_mass (b : Bool) (E : Set Tape) (hE : MeasurableSet E) :
    clockTapeLaw (bitEvent b ∩ shift 1 ⁻¹' E) = (2 : ℝ≥0∞)⁻¹ * clockTapeLaw E := by
  rw [Set.inter_comm, ← Measure.restrict_apply ((measurable_shift 1) hE),
    ← Measure.map_apply (measurable_shift 1) hE, map_shift_restrict_bit,
    smul_apply, smul_eq_mul]

/-- Complete excursion payment under the original chronological tape law.
The RHS averages the actual two signed postdeparture budgets. -/
theorem lagBias_complete_squared_payment (k L m : ℕ) (eps : ℝ≥0) (x : OddOffset) :
    (eps ^ 2) * clockTapeLaw (lagBad k L m eps x) ≤
      (2 : ℝ≥0∞)⁻¹ *
        (ENNReal.ofReal (4 * (2 * (L : ℝ) * ((k : ℝ) + 1)) ^ 2 *
          (payment (advance ⟨0, (x : ℤ)⟩ false) + 20 * walkBudget (2 * m) 1)) +
        ENNReal.ofReal (4 * (2 * (L : ℝ) * ((k : ℝ) + 1)) ^ 2 *
          (payment (advance ⟨0, (x : ℤ)⟩ true) + 20 * walkBudget (2 * m) 1))) := by
  let pf : State := advance ⟨0, (x : ℤ)⟩ false
  let pt : State := advance ⟨0, (x : ℤ)⟩ true
  have hf : pf.level = 1 := by simp [pf, x.property]
  have ht : pt.level = 1 := by simp [pt, x.property]
  have hmass : clockTapeLaw (lagBad k L m eps x) ≤
      (2 : ℝ≥0∞)⁻¹ * clockTapeLaw (prefixBad k L (2 * m) eps pf) +
      (2 : ℝ≥0∞)⁻¹ * clockTapeLaw (prefixBad k L (2 * m) eps pt) := by
    calc
      _ ≤ clockTapeLaw ((bitEvent false ∩ shift 1 ⁻¹' prefixBad k L (2 * m) eps pf) ∪
        (bitEvent true ∩ shift 1 ⁻¹' prefixBad k L (2 * m) eps pt)) :=
          measure_mono (lagBad_subset_firstbit k L m eps x)
      _ ≤ clockTapeLaw (bitEvent false ∩ shift 1 ⁻¹' prefixBad k L (2 * m) eps pf) +
        clockTapeLaw (bitEvent true ∩ shift 1 ⁻¹' prefixBad k L (2 * m) eps pt) :=
          measure_union_le _ _
      _ = _ := by rw [firstbit_future_mass false _ (measurableSet_prefixBad _ _ _ _ pf),
        firstbit_future_mass true _ (measurableSet_prefixBad _ _ _ _ pt)]
  have hbf := actualBiasDifference_squared_maximal k L (2 * m) pf eps
  have hbt := actualBiasDifference_squared_maximal k L (2 * m) pt eps
  rw [hf] at hbf
  rw [ht] at hbt
  calc
    _ ≤ (eps ^ 2 : ℝ≥0∞) *
        ((2 : ℝ≥0∞)⁻¹ * clockTapeLaw (prefixBad k L (2 * m) eps pf) +
         (2 : ℝ≥0∞)⁻¹ * clockTapeLaw (prefixBad k L (2 * m) eps pt)) :=
      by simpa only [mul_comm] using mul_le_mul_left hmass (eps ^ 2 : ℝ≥0∞)
    _ = (2 : ℝ≥0∞)⁻¹ *
        ((eps ^ 2 : ℝ≥0∞) * clockTapeLaw (prefixBad k L (2 * m) eps pf) +
         (eps ^ 2 : ℝ≥0∞) * clockTapeLaw (prefixBad k L (2 * m) eps pt)) := by ring
    _ ≤ _ := by
      simpa only [pf, pt, prefixBad, mul_comm] using
        mul_le_mul_left (add_le_add hbf hbt) ((2 : ℝ≥0∞)⁻¹)

end
end Collatz.N04ActualLagPayment
