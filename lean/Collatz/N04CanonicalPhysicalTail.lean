import Collatz.N04CapClockPayment
import Collatz.N04HoldingClockRareLimits
import Collatz.N04LowClockRareLimits
import Collatz.N04LagRareLimit
import Collatz.N04HighClockRarePayment
import Collatz.N04ClockDeadlineTransfer

/-!
# Unconditional canonical N04 physical tail

The seven component payments are the actual complete raw rewards. The cap
is chosen before the lag, and each selected lag is fixed before the cutoff.
All source estimates are consumed directly; no rare-clock or one-excursion
estimate is passed as a hypothesis. The final conclusion uses the literal
canonical absorption clock and all-departure count.
-/

namespace Collatz.N04CanonicalPhysicalTail

noncomputable section

open Set MeasureTheory Filter
open Collatz.ShortcutPair Collatz.N04ClockMartingale Collatz.N04DeparturePayloads
open Collatz.N04DirectionExtraction Collatz.N04ActualClockEndpoints
open Collatz.N04ActualClockPayments Collatz.N04ActualLagPayment
open Collatz.N04CapClockPayment Collatz.N04ValuationTailControl
open Collatz.N04ValuationTailProfile Collatz.N04ValuationTailConcentration
open Collatz.N04ValuationTailRareLimit Collatz.N04HoldingClockRareLimits
open Collatz.N04LowClockRareLimits Collatz.N04LagRareLimit
open Collatz.N04HighClockRarePayment Collatz.N04ClockDeadlineTransfer
open Collatz.N04CanonicalTailAssembly Collatz.N04RelativeClockAssembly
open Collatz.N04StoppedClockMartingale Collatz.N04EvenClockControl
open scoped BigOperators Topology Classical

def componentValue (k L : ℕ) (x : OddOffset) : Fin 7 → Tape → ℝ :=
  ![holdingCompensation true x, holdingCompensation false x,
    completedReward (tailReward k) x, boundaryPayment k x,
    lagBias k L x, lowPayment k L x, highPayment k L x]

def componentEvent (k L n : ℕ) (x : OddOffset) (δ : ℝ) (i : Fin 7) : Set Tape :=
  {W | returns x W ∧ n ≤ K x W ∧ δ * ((K x W : ℝ) + 1) < |componentValue k L x i W|}

theorem complete_seven_identity (k L : ℕ) (x : OddOffset) (W : Tape) (hret : returns x W) :
    excursionLength x W - 2 * ((K x W : ℝ) + 1) =
      holdingCompensation true x W + holdingCompensation false x W + capPayment k x W +
        boundaryPayment k x W + lagBias k L x W + lowPayment k L x W + highPayment k L x W := by
  have hm : T x W < T x W + 1 := by omega
  have h := actual_seven_payment_identity (T x W + 1) k L x W hret hm
  rw [oddClock_firstReturn_centered _ x W hret hm,
    evenClock_firstReturn_centered _ x W hret hm] at h
  simpa only [excursionLength, holdingCompensation, Bool.false_eq_true, ite_true, ite_false] using h

/-- Every actual clock exception is covered by the seven actual component
exceptions once the concrete profile mean is below the selected threshold. -/
theorem clockError_component_cover (k L n : ℕ) (x : OddOffset) (δ : ℝ)
    (_hδ : 0 < δ) (hmean : tailMean k ≤ δ) :
    integerClockError x (8 * δ) n ⊆ ⋃ i : Fin 7, componentEvent k L n x δ i := by
  rintro W ⟨hret, hcount, hbad⟩
  by_contra hnot
  let V : ℝ := (K x W : ℝ) + 1
  have hbound (i : Fin 7) : |componentValue k L x i W| ≤ δ * V := by
    by_contra hn
    exact hnot (Set.mem_iUnion.mpr ⟨i, hret, hcount, lt_of_not_ge hn⟩)
  have hT : (T x W : ℝ) ≤ V := by
    have hn : (K x W : ℝ) + 1 = 2 * (T x W : ℝ) := by exact_mod_cast K_add_one_eq_two_T x W hret
    dsimp only [V]
    nlinarith [Nat.cast_nonneg (α := ℝ) (T x W)]
  have ha : 0 ≤ tailMean k := by unfold tailMean layerMean; positivity
  have hcap : |capPayment k x W| ≤ (tailMean k + δ) * V := by
    have h := actual_cap_centered_payment k x W hret
    have hc := hbound 2
    change |completedReward (tailReward k) x W| ≤ δ * V at hc
    have hm := mul_le_mul_of_nonneg_left hT ha
    nlinarith
  have hodd := hbound 0
  have heven := hbound 1
  have hboundary := hbound 3
  have hlag := hbound 4
  have hlow := hbound 5
  have hhigh := hbound 6
  change |holdingCompensation true x W| ≤ δ * V at hodd
  change |holdingCompensation false x W| ≤ δ * V at heven
  change |boundaryPayment k x W| ≤ δ * V at hboundary
  change |lagBias k L x W| ≤ δ * V at hlag
  change |lowPayment k L x W| ≤ δ * V at hlow
  change |highPayment k L x W| ≤ δ * V at hhigh
  have h := seven_payment_bound (endpoint := 0) (complete_seven_identity k L x W hret) hodd heven hcap
    hboundary hlag (by simpa only [add_zero] using hlow) hhigh
  have hcoef : 7 * δ + tailMean k ≤ 8 * δ := by linarith
  have hp := mul_le_mul_of_nonneg_right hcoef (show 0 ≤ V by dsimp [V]; positivity)
  change (8 * δ) * V < |excursionLength x W - 2 * V| at hbad
  change |excursionLength x W - 2 * V| ≤ (7 * δ + tailMean k) * V + 0 at h
  linarith

theorem clockError_probability_cover (k L n : ℕ) (x : OddOffset) (δ : ℝ)
    (hδ : 0 < δ) (hmean : tailMean k ≤ δ) :
    clockTapeLaw.real (integerClockError x (8 * δ) n) ≤
      ∑ i : Fin 7, clockTapeLaw.real (componentEvent k L n x δ i) :=
  (measureReal_mono (clockError_component_cover k L n x δ hδ hmean)).trans
    (measureReal_iUnion_fintype_le _)

/-- Every fixed component except the high predictable score already has
the required critical rare-event decay, at the actual departure x. -/
theorem fixed_component_rare_limit (k L : ℕ) (hk : 3 ≤ k) (x : OddOffset)
    (δ : ℝ) (hδ : 0 < δ) (i : Fin 6) :
    Tendsto (fun n : ℕ => Real.sqrt (n : ℝ) * clockTapeLaw.real
      (componentEvent k L n x δ i.castSucc)) atTop (𝓝 0) := by
  fin_cases i
  · simpa [componentEvent, componentValue, holdingCompensation] using
      odd_compensation_rare_limit x δ hδ
  · simpa [componentEvent, componentValue, holdingCompensation] using
      even_compensation_rare_limit x δ hδ
  · simpa [componentEvent, componentValue, centeredTailEvent] using centeredTail_rare_limit k hk x δ hδ
  · simpa [componentEvent, componentValue, boundaryEvent] using boundaryPayment_rare_limit k x δ hδ
  · simpa [componentEvent, componentValue, lagEvent] using actual_lag_rare_limit k L x δ hδ
  · simpa [componentEvent, componentValue, lowEvent] using lowPayment_rare_limit k L x δ hδ

/-- The actual integer rare-clock estimate, consuming the concrete profile,
Haar envelope, occupation, Green and compensated-clock producers. -/
theorem actual_integer_clock_error : ActualIntegerClockError := by
  intro x q hq
  let δ : ℝ := q / 8
  have hδ : 0 < δ := by dsimp [δ]; positivity
  obtain ⟨j, hj⟩ := ((tailMean_shift_tendsto_zero).eventually_lt_const hδ).exists
  let k : ℕ := j + 3
  have hk : 3 ≤ k := by dsimp [k]; omega
  have hmean : tailMean k ≤ δ := hj.le
  apply tendsto_order.mpr
  constructor
  · intro a ha
    exact Eventually.of_forall (fun n => ha.trans_le
      (mul_nonneg (Real.sqrt_nonneg _) measureReal_nonneg))
  · intro b hb
    let C : ℝ := b * δ / 64
    have hC : 0 < C := by dsimp [C]; positivity
    obtain ⟨L, _hL, hhigh⟩ := exists_highPayment_small_sqrt_budget k C δ hC hδ
    have hfixed : Tendsto (fun n : ℕ => ∑ i : Fin 6, Real.sqrt (n : ℝ) * clockTapeLaw.real
        (componentEvent k L n x δ i.castSucc)) atTop (𝓝 0) := by
      simpa using tendsto_finsetSum Finset.univ (fun i _ => fixed_component_rare_limit k L hk x δ hδ i)
    filter_upwards [hfixed.eventually_lt_const (show 0 < b / 2 by linarith), hhigh x]
      with n hn hH
    have hc := mul_le_mul_of_nonneg_left (clockError_probability_cover k L n x δ hδ hmean)
      (Real.sqrt_nonneg (n : ℝ))
    have he : 8 * δ = q := by dsimp [δ]; ring
    rw [he, Finset.mul_sum, Fin.sum_univ_castSucc] at hc
    have hH' : Real.sqrt (n : ℝ) * clockTapeLaw.real (componentEvent k L n x δ 6) ≤ b / 2 := by
      have hcoef : 32 * C / δ = b / 2 := by dsimp [C]; field_simp [ne_of_gt hδ]; ring
      rw [hcoef] at hH
      simpa [componentEvent, componentValue, highBad] using hH
    have hlast : (Fin.last 6 : Fin 7) = 6 := by decide
    rw [hlast] at hc
    linarith

theorem canonical_one_excursion_limit : PhysicalOneExcursionLimit :=
  actual_one_excursion_limit_of_integer actual_integer_clock_error

/-- Canonical N04 itself: the literal physical Haar absorption clock and
literal finite departure count, with no remaining one-excursion supplier. -/
theorem canonical_physical_tail :
    Tendsto (fun t => Real.sqrt t * clockTapeLaw.real
      {Z | t < (Collatz.N04AEDepartureLawTransfer.canonicalAbsorptionTime Z : ℝ)}) atTop
      (𝓝 (2 * (∫ Z, (Collatz.N04AEDepartureLawTransfer.canonicalFiniteDepartureCount Z : ℝ) ∂clockTapeLaw) /
        Real.sqrt Real.pi)) :=
  canonical_physical_coefficient canonical_one_excursion_limit

end
end Collatz.N04CanonicalPhysicalTail
