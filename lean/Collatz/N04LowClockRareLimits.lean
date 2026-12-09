import Collatz.N04ActualClockPayments
import Collatz.N04ValuationTailControl

/-!
# Complete low-level and boundary clock payments

Both payments are the actual chronological first-return raw sums. The
postdeparture adapter identifies their nonnegative majorants with the
completed Green counts, whose integrability and expectations were proved
from finite horizons. No future count is used in a holding mean.
-/

namespace Collatz.N04LowClockRareLimits

noncomputable section

open Set Filter MeasureTheory
open Collatz.ShortcutPair Collatz.N04ClockMartingale Collatz.N04StoppedFreshTape
open Collatz.N04DeparturePayloads Collatz.N04DirectionExtraction
open Collatz.N04ExcursionProcess Collatz.N04EpochExtraction
open Collatz.N04StoppedHoldingMoments Collatz.N04KilledEpochOccupation
open Collatz.N04EpochLevelLaw Collatz.N04ActualClockEndpoints
open Collatz.N04ActualClockPayments Collatz.N04ValuationTailControl
open scoped BigOperators Classical Topology

/-- Removing the literal departure term from a completed raw sum shifts
the remaining raw indices by exactly one. -/
theorem rawSum_postdeparture (f : State → ℝ) (x : OddOffset) (W : Tape)
    (hret : returns x W) (hf0 : f (⟨0, (x : ℤ)⟩ : State) = 0) :
    rawSum f x W (firstReturn (x, W)) =
      ∑ r ∈ Finset.range (firstReturn (x, W) - 1), f (rawFutureState x (r + 1) W) := by
  have hr := firstReturn_ge_two x W hret
  have heq : firstReturn (x, W) = (firstReturn (x, W) - 1) + 1 := by omega
  unfold rawSum
  rw [heq, Finset.sum_range_succ']
  have hzero : rawFutureState x 0 W = (⟨0, (x : ℤ)⟩ : State) := rfl
  rw [hzero, hf0, add_zero]
  simp only [Nat.add_sub_cancel]

/-- The full raw level-one visit count excludes departure and is exactly
the existing completed Green count at chart level zero. -/
theorem raw_boundary_visits_eq (x : OddOffset) (W : Tape) (hret : returns x W) :
    rawSum (canonicalVisitReward 1) x W (firstReturn (x, W)) = lowVisits 0 x W := by
  rw [rawSum_postdeparture _ x W hret (by simp [canonicalVisitReward]), lowVisits_raw_sum]
  simp only [Nat.zero_add, Finset.sum_range_one, Nat.mul_zero]

/-- The low Cesaro strip uses the source's exact chart cutoff 2L. -/
theorem raw_low_visits_eq (L : ℕ) (x : OddOffset) (W : Tape) (hret : returns x W) :
    rawSum (lowVisitReward L) x W (firstReturn (x, W)) = lowVisits (2 * L) x W := by
  have hnot : ¬integerEpoch (⟨0, (x : ℤ)⟩ : State) := by
    rw [integerEpoch_iff]
    norm_num
  rw [rawSum_postdeparture _ x W hret (by simp [lowVisitReward, hnot]), lowVisits_actual_epochs]
  rfl

theorem boundaryPayment_le_green (k : ℕ) (x : OddOffset) (W : Tape) (hret : returns x W) :
    |boundaryPayment k x W| ≤ lowVisits 0 x W := by
  have h := actual_boundary_payment_bound k x W
  rw [raw_boundary_visits_eq x W hret] at h
  exact h

theorem lowPayment_le_green (k L : ℕ) (x : OddOffset) (W : Tape) (hret : returns x W) :
    |lowPayment k L x W| ≤ ((k : ℝ) + 1) * lowVisits (2 * L) x W := by
  have h := actual_low_payment_bound k L x W
  rw [raw_low_visits_eq L x W hret] at h
  exact h

def boundaryEvent (k n : ℕ) (x : OddOffset) (delta : ℝ) : Set Tape :=
  {W | returns x W ∧ n ≤ K x W ∧
    delta * ((K x W : ℝ) + 1) < |boundaryPayment k x W|}

def lowEvent (k L n : ℕ) (x : OddOffset) (delta : ℝ) : Set Tape :=
  {W | returns x W ∧ n ≤ K x W ∧
    delta * ((K x W : ℝ) + 1) < |lowPayment k L x W|}

/-- A deterministic domination by the genuine completed Green count
gives its rare event bound even for a tape-dependent lifetime. -/
theorem green_payment_event_bound (C : ℕ) (x : OddOffset) (P : Tape → ℝ)
    (c : ℝ) (hc : 0 < c)
    (hP : ∀ W, returns x W → |P W| ≤ c * lowVisits C x W)
    (delta : ℝ) (hdelta : 0 < delta) (n : ℕ) (hn : 0 < n) :
    clockTapeLaw.real {W | returns x W ∧ n ≤ K x W ∧
      delta * ((K x W : ℝ) + 1) < |P W|} ≤
        2 * ((C : ℝ) + 1) * c / (delta * (n : ℝ)) := by
  have heps : 0 < delta / c := div_pos hdelta hc
  have hsub : {W | returns x W ∧ n ≤ K x W ∧
      delta * ((K x W : ℝ) + 1) < |P W|} ⊆
      {W | n ≤ K x W ∧ (delta / c) * ((K x W : ℝ) + 1) < lowVisits C x W} := by
    intro W hW
    refine ⟨hW.2.1, ?_⟩
    have hlt := lt_of_lt_of_le hW.2.2 (hP W hW.1)
    have heq : (delta / c) * ((K x W : ℝ) + 1) =
        (delta * ((K x W : ℝ) + 1)) / c := by ring
    rw [heq]
    exact (div_lt_iff₀ hc).2 (by simpa only [mul_comm] using hlt)
  have hm := measureReal_mono (μ := clockTapeLaw) hsub (measure_ne_top _ _)
  have hb := lowVisits_relative_payment C x (K x) heps n hn
  apply (hm.trans hb).trans_eq
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  field_simp [ne_of_gt hc, ne_of_gt hdelta, ne_of_gt hnR]

/-- Exact boundary payment has a uniform signed-offset 2/(delta*n) bound. -/
theorem boundary_event_bound (k : ℕ) (x : OddOffset) (delta : ℝ)
    (hdelta : 0 < delta) (n : ℕ) (hn : 0 < n) :
    clockTapeLaw.real (boundaryEvent k n x delta) ≤ 2 / (delta * (n : ℝ)) := by
  have h := green_payment_event_bound 0 x (boundaryPayment k x) 1 (by norm_num)
    (fun W hW => by simpa only [one_mul] using boundaryPayment_le_green k x W hW)
    delta hdelta n hn
  simpa only [boundaryEvent, Nat.cast_zero, zero_add, mul_one] using h

/-- Exact low Cesaro payment has a uniform signed-offset Green/Markov bound. -/
theorem low_event_bound (k L : ℕ) (x : OddOffset) (delta : ℝ)
    (hdelta : 0 < delta) (n : ℕ) (hn : 0 < n) :
    clockTapeLaw.real (lowEvent k L n x delta) ≤
      2 * (((2 * L : ℕ) : ℝ) + 1) * ((k : ℝ) + 1) / (delta * (n : ℝ)) :=
  green_payment_event_bound (2 * L) x (lowPayment k L x) ((k : ℝ) + 1)
    (by positivity) (fun W hW => lowPayment_le_green k L x W hW) delta hdelta n hn

/-- A genuine 1/n mass bound vanishes after multiplication by sqrt(n).
The premise is an already-proved finite event bound, rather than an
integrability or law premise for a completed payment. -/
theorem sqrt_rare_of_inverse_bound (A : ℕ → Set Tape) (D : ℝ)
    (hb : ∀ n, 0 < n → clockTapeLaw.real (A n) ≤ D / (n : ℝ)) :
    Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * clockTapeLaw.real (A n)) atTop (𝓝 0) := by
  have hroot : Tendsto (fun n : ℕ => Real.sqrt (n : ℝ)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
  have ht : Tendsto (fun n : ℕ => D / Real.sqrt (n : ℝ)) atTop (𝓝 0) :=
    hroot.const_div_atTop D
  apply squeeze_zero' (Eventually.of_forall (fun n =>
    mul_nonneg (Real.sqrt_nonneg _) measureReal_nonneg)) _ ht
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hmul := mul_le_mul_of_nonneg_left (hb n (by omega)) (Real.sqrt_nonneg (n : ℝ))
  have heq : Real.sqrt (n : ℝ) * (D / (n : ℝ)) = D / Real.sqrt (n : ℝ) := by
    calc
      _ = D * (Real.sqrt (n : ℝ) / (n : ℝ)) := by ring
      _ = D * (1 / Real.sqrt (n : ℝ)) := by rw [Real.sqrt_div_self']
      _ = _ := by ring
  rw [heq] at hmul
  exact hmul

/-- The complete actual ordinary-boundary exception is o(n^(-1/2)). -/
theorem boundaryPayment_rare_limit (k : ℕ) (x : OddOffset) (delta : ℝ) (hdelta : 0 < delta) :
    Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) *
      clockTapeLaw.real (boundaryEvent k n x delta)) atTop (𝓝 0) := by
  apply sqrt_rare_of_inverse_bound _ (2 / delta)
  intro n hn
  have h := boundary_event_bound k x delta hdelta n hn
  apply h.trans_eq
  rw [div_div]

/-- The complete actual fixed low-Cesaro-strip exception is o(n^(-1/2)). -/
theorem lowPayment_rare_limit (k L : ℕ) (x : OddOffset) (delta : ℝ) (hdelta : 0 < delta) :
    Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) *
      clockTapeLaw.real (lowEvent k L n x delta)) atTop (𝓝 0) := by
  apply sqrt_rare_of_inverse_bound _
    (2 * (((2 * L : ℕ) : ℝ) + 1) * ((k : ℝ) + 1) / delta)
  intro n hn
  have h := low_event_bound k L x delta hdelta n hn
  apply h.trans_eq
  rw [div_div]

end
end Collatz.N04LowClockRareLimits
