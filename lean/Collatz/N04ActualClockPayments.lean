import Collatz.N04ActualLagPayment
import Collatz.N04ExactHoldingMean

/-! Exact seven-payment decomposition on the actual complete integer
excursion. Every payment is a chronological raw sum. The final killing
direction, level-one exception and low Cesaro strip are retained. -/

namespace Collatz.N04ActualClockPayments

noncomputable section

open Set MeasureTheory
open Collatz.ShortcutPair Collatz.N04ClockMartingale Collatz.N04ExcursionProcess
open Collatz.N04EpochExtraction Collatz.N04EpochLevelLaw Collatz.N04ClockControl
open Collatz.N04DeparturePayloads Collatz.N04DirectionExtraction
open Collatz.N04StoppedClockMartingale Collatz.N04EvenClockControl
open Collatz.N04RelativeClockAssembly Collatz.N04EpochResolvent
open Collatz.N04ActualBiasMartingale Collatz.N04ActualClockEndpoints
open Collatz.N04ActualLagPayment Collatz.N04ExactHoldingMean
open Collatz.N04ValuationTailProfile Collatz.N04KilledEpochOccupation
open scoped BigOperators Classical

def capInteriorReward (k : ℕ) (p : State) : ℝ :=
  if integerEpoch p ∧ p.level ≠ 1 then actualCapError k p else 0

def capBoundaryReward (k : ℕ) (p : State) : ℝ :=
  if integerEpoch p ∧ p.level = 1 then actualCapError k p else 0

def lowCesaroReward (k L : ℕ) (p : State) : ℝ :=
  if integerEpoch p ∧ epochIndex p ≤ 2 * L then epochCesaro (cappedEpochBias k) L p else 0

def highCesaroReward (k L : ℕ) (p : State) : ℝ :=
  if integerEpoch p ∧ 2 * L < epochIndex p then epochCesaro (cappedEpochBias k) L p else 0

def capPayment (k : ℕ) (x : OddOffset) (W : Tape) : ℝ :=
  rawSum (capInteriorReward k) x W (firstReturn (x, W))

def boundaryPayment (k : ℕ) (x : OddOffset) (W : Tape) : ℝ :=
  rawSum (capBoundaryReward k) x W (firstReturn (x, W))

def lowPayment (k L : ℕ) (x : OddOffset) (W : Tape) : ℝ :=
  rawSum (lowCesaroReward k L) x W (firstReturn (x, W))

def highPayment (k L : ℕ) (x : OddOffset) (W : Tape) : ℝ :=
  rawSum (highCesaroReward k L) x W (firstReturn (x, W))

theorem evenPredictable_off_epoch (p : State) (hp : ¬integerEpoch p) : evenPredictable p = 0 := by
  have he : ¬evenEntry p := by
    simpa only [evenEntry, integerEpoch_iff] using hp
  simp only [evenPredictable, he, ite_false]

/-- Exact single-state predictable excess partition. -/
theorem actual_predictable_payment_partition (k L : ℕ) (p : State) :
    evenPredictable p - (evenEntryCount p : ℝ) =
      capInteriorReward k p + capBoundaryReward k p + actualBiasDifference k L p +
        lowCesaroReward k L p + highCesaroReward k L p := by
  by_cases hp : integerEpoch p
  · have he : evenEntry p := by simpa only [evenEntry, integerEpoch_iff] using hp
    have hc : cappedEpochBias k p = actualCapReward k p := by
      simp only [cappedEpochBias, hp, ite_true, actualCapReward]
    have hcap : capInteriorReward k p + capBoundaryReward k p = actualCapError k p := by
      by_cases hlev : p.level = 1 <;> simp [capInteriorReward, capBoundaryReward, hp, hlev]
    have hces : lowCesaroReward k L p + highCesaroReward k L p =
        epochCesaro (cappedEpochBias k) L p := by
      by_cases hlo : epochIndex p ≤ 2 * L
      · simp [lowCesaroReward, highCesaroReward, hp, hlo, show ¬2 * L < epochIndex p by omega]
      · simp [lowCesaroReward, highCesaroReward, hp, hlo, show 2 * L < epochIndex p by omega]
    rw [show capInteriorReward k p + capBoundaryReward k p + actualBiasDifference k L p +
        lowCesaroReward k L p + highCesaroReward k L p =
      (capInteriorReward k p + capBoundaryReward k p) + actualBiasDifference k L p +
        (lowCesaroReward k L p + highCesaroReward k L p) by ring, hcap, hces]
    simp only [actualBiasDifference, hp, ite_true, hc, actualCapError,
      evenEntryCount, he, Nat.cast_one]
    ring
  · have he : ¬evenEntry p := by simpa only [evenEntry, integerEpoch_iff] using hp
    simp only [evenPredictable_off_epoch p hp, evenEntryCount, he, ite_false,
      Nat.cast_zero, capInteriorReward, capBoundaryReward, actualBiasDifference,
      lowCesaroReward, highCesaroReward, hp, false_and, ite_false, sub_self,
      add_zero]

theorem actual_predictable_sum_partition (k L : ℕ) (x : OddOffset) (W : Tape) :
    rawSum evenPredictable x W (firstReturn (x, W)) - (T x W : ℝ) =
      capPayment k x W + boundaryPayment k x W + lagBias k L x W +
        lowPayment k L x W + highPayment k L x W := by
  unfold capPayment boundaryPayment lagBias lowPayment highPayment rawSum T rawCount
  rw [Nat.cast_sum, ← Finset.sum_sub_distrib]
  simp_rw [actual_predictable_payment_partition k L]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
    Finset.sum_add_distrib, Finset.sum_add_distrib]

/-- Seven concrete chronological payments, with the exact source R/K/T
normalization supplied by the literal endpoint theorem. -/
theorem actual_seven_payment_identity (m k L : ℕ) (x : OddOffset) (W : Tape)
    (hret : returns x W) (hm : T x W < m) :
    (firstReturn (x, W) : ℝ) - 2 * ((K x W : ℝ) + 1) =
      oddClock m (x : ℤ) (firstReturn (x, W)) W +
      evenClock m (x : ℤ) (firstReturn (x, W)) W +
      capPayment k x W + boundaryPayment k x W + lagBias k L x W +
      lowPayment k L x W + highPayment k L x W := by
  rw [actual_clock_centered_endpoint m x W hret hm,
    actual_predictable_sum_partition k L x W]
  ring

theorem capInteriorReward_abs_le (k : ℕ) (p : State) :
    |capInteriorReward k p| ≤
      if integerEpoch p then tailProfile k (epochIndex p) else 0 := by
  by_cases hp : integerEpoch p
  · by_cases hl : p.level = 1
    · simp only [capInteriorReward, hp, hl, ne_eq, not_true_eq_false, and_false,
        ite_false, ite_true, abs_zero]
      exact tailProfile_nonneg _ _
    · have hb := actual_epoch_cap_error k p hp
      have hz : canonicalVisitReward 1 p = 0 := by simp [canonicalVisitReward, hl]
      rw [hz, add_zero] at hb
      rw [capInteriorReward, ite_eq_left ⟨hp, hl⟩, ite_eq_left hp]
      exact hb
  · simp only [capInteriorReward, hp, false_and, ite_false, abs_zero, le_refl]

theorem capBoundaryReward_abs_le (k : ℕ) (p : State) :
    |capBoundaryReward k p| ≤ canonicalVisitReward 1 p := by
  by_cases hp : integerEpoch p ∧ p.level = 1
  · rw [capBoundaryReward, ite_eq_left hp]
    have hb := actual_epoch_cap_error k p hp.1
    have hi : epochIndex p = 0 := by simp [epochIndex, hp.2]
    change |actualCapError k p| ≤ tailProfile k (epochIndex p) + canonicalVisitReward 1 p at hb
    simpa only [hi, tailProfile_zero, zero_add] using hb
  · rw [capBoundaryReward, ite_eq_right hp, abs_zero]
    exact canonicalVisitReward_nonneg _ _

theorem epochCesaro_capped_abs_le (k L : ℕ) (p : State) :
    |epochCesaro (cappedEpochBias k) L p| ≤ (k : ℝ) + 1 := by
  have hs : |∑ i ∈ Finset.range (L + 1), Qpow (cappedEpochBias k) (L + i) p| ≤
      (L + 1 : ℕ) * ((k : ℝ) + 1) := by
    calc
      _ ≤ ∑ i ∈ Finset.range (L + 1), |Qpow (cappedEpochBias k) (L + i) p| :=
        Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range (L + 1), ((k : ℝ) + 1) :=
        Finset.sum_le_sum (fun i _ => Qpow_abs_le (by positivity)
          (cappedEpochBias_abs_le k) (L + i) p)
      _ = _ := by simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  unfold epochCesaro
  rw [abs_div, abs_of_pos (by positivity : (0 : ℝ) < (L + 1 : ℕ))]
  exact (div_le_iff₀ (by positivity : (0 : ℝ) < (L + 1 : ℕ))).mpr (by
    simpa only [mul_comm] using hs)

def lowVisitReward (L : ℕ) (p : State) : ℝ :=
  if integerEpoch p ∧ epochIndex p ≤ 2 * L then 1 else 0

theorem lowCesaroReward_abs_le (k L : ℕ) (p : State) :
    |lowCesaroReward k L p| ≤ ((k : ℝ) + 1) * lowVisitReward L p := by
  by_cases hp : integerEpoch p ∧ epochIndex p ≤ 2 * L
  · rw [lowCesaroReward, lowVisitReward, ite_eq_left hp, ite_eq_left hp, mul_one]
    exact epochCesaro_capped_abs_le k L p
  · simp only [lowCesaroReward, lowVisitReward, hp, ite_false, abs_zero, mul_zero, le_refl]

theorem rawSum_abs_le (f g : State → ℝ) (hfg : ∀ p, |f p| ≤ g p)
    (x : OddOffset) (W : Tape) (N : ℕ) : |rawSum f x W N| ≤ rawSum g x W N := by
  calc
    _ ≤ ∑ r ∈ Finset.range N, |f (rawFutureState x r W)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := Finset.sum_le_sum (fun r _ => hfg _)

theorem actual_cap_payment_bound (k : ℕ) (x : OddOffset) (W : Tape) :
    |capPayment k x W| ≤ rawSum (fun p =>
      if integerEpoch p then tailProfile k (epochIndex p) else 0) x W (firstReturn (x, W)) :=
  rawSum_abs_le _ _ (capInteriorReward_abs_le k) x W _

theorem actual_boundary_payment_bound (k : ℕ) (x : OddOffset) (W : Tape) :
    |boundaryPayment k x W| ≤ rawSum (canonicalVisitReward 1) x W (firstReturn (x, W)) :=
  rawSum_abs_le _ _ (capBoundaryReward_abs_le k) x W _

theorem actual_low_payment_bound (k L : ℕ) (x : OddOffset) (W : Tape) :
    |lowPayment k L x W| ≤ ((k : ℝ) + 1) *
      rawSum (lowVisitReward L) x W (firstReturn (x, W)) := by
  have h := rawSum_abs_le _ _ (lowCesaroReward_abs_le k L) x W (firstReturn (x, W))
  simpa only [lowPayment, rawSum, Finset.mul_sum] using h

/-- Actual seven-payment bound. Its premise is now a theorem of the
literal complete excursion; the seven numerical payments stay explicit. -/
theorem actual_seven_payment_bound (m k L : ℕ) (x : OddOffset) (W : Tape)
    (hret : returns x W) (hm : T x W < m) :
    |(firstReturn (x, W) : ℝ) - 2 * ((K x W : ℝ) + 1)| ≤
      |oddClock m (x : ℤ) (firstReturn (x, W)) W| +
      |evenClock m (x : ℤ) (firstReturn (x, W)) W| +
      |capPayment k x W| + |boundaryPayment k x W| + |lagBias k L x W| +
      |lowPayment k L x W| + |highPayment k L x W| := by
  rw [actual_seven_payment_identity m k L x W hret hm]
  have h1 := abs_add_le
    (oddClock m (x : ℤ) (firstReturn (x, W)) W)
    (evenClock m (x : ℤ) (firstReturn (x, W)) W)
  have h2 := abs_add_le
    (oddClock m (x : ℤ) (firstReturn (x, W)) W + evenClock m (x : ℤ) (firstReturn (x, W)) W)
    (capPayment k x W)
  have h3 := abs_add_le
    (oddClock m (x : ℤ) (firstReturn (x, W)) W + evenClock m (x : ℤ) (firstReturn (x, W)) W +
      capPayment k x W) (boundaryPayment k x W)
  have h4 := abs_add_le
    (oddClock m (x : ℤ) (firstReturn (x, W)) W + evenClock m (x : ℤ) (firstReturn (x, W)) W +
      capPayment k x W + boundaryPayment k x W) (lagBias k L x W)
  have h5 := abs_add_le
    (oddClock m (x : ℤ) (firstReturn (x, W)) W + evenClock m (x : ℤ) (firstReturn (x, W)) W +
      capPayment k x W + boundaryPayment k x W + lagBias k L x W) (lowPayment k L x W)
  have h6 := abs_add_le
    (oddClock m (x : ℤ) (firstReturn (x, W)) W + evenClock m (x : ℤ) (firstReturn (x, W)) W +
      capPayment k x W + boundaryPayment k x W + lagBias k L x W + lowPayment k L x W)
    (highPayment k L x W)
  linarith only [h1, h2, h3, h4, h5, h6]

end
end Collatz.N04ActualClockPayments
