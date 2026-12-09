import Collatz.N04EvenClockControl

/-!
# Exact physical-clock and predictable-bias assembly

The final even holding is retained as a zero slot. The deterministic
identities and exceptional-event cover use the exact source normalization
`K+1=2T`. This module assumes neither a clock law of large numbers nor the
final joint relative little-o estimate. The remaining probabilistic suppliers
are visible through the independently named component events.
-/

namespace Collatz.N04RelativeClockAssembly

noncomputable section

open Set MeasureTheory Filter
open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04ClockControl
open Collatz.N04ClockTypicality Collatz.N04EvenClockControl
open Collatz.N04ClockMartingale Collatz.N04ExcursionProcess Collatz.N04StoppedClockMartingale
open scoped BigOperators ENNReal Classical

def positiveDirection (p : State) : ℝ := if 0 < p.level ∧ p.offset % 2 ≠ 0 then 1 else 0

theorem actual_positive_step_partition (p : State) :
    (if 0 < p.level then (1 : ℝ) else 0) =
      positiveDirection p + (oddHold p : ℝ) + (evenHold p : ℝ) := by
  by_cases hp : p.level = 0
  · simp [positiveDirection, oddHold, evenHold, hp]
  · have hpos : 0 < p.level := Nat.pos_of_ne_zero hp
    by_cases hd : p.offset % 2 = 0
    · by_cases hs : p.level % 2 = 0
      · simp [positiveDirection, oddHold, evenHold, hpos, hd, hs]
      · have hodd : p.level % 2 = 1 := by omega
        simp [positiveDirection, oddHold, evenHold, hpos, hd, hodd]
    · simp [positiveDirection, oddHold, evenHold, hpos, hd]

/-- Literal finite chronological physical clock, including departure and
excluding every later boundary coast, decomposes into its actual raw rewards. -/
theorem actual_physical_direction_holding_partition (N : ℕ) (p : State) (Z : Tape) :
    physicalClock N p Z = 1 + pathCount positiveDirection N p Z +
      pathCount (fun q => (oddHold q : ℝ)) N p Z + pathCount (fun q => (evenHold q : ℝ)) N p Z := by
  simp only [physicalClock, pathCount_eq_sum]
  simp_rw [actual_positive_step_partition]
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  ring

/-- K+1 direction steps, odd holding sum and even holding sum, including
an explicit final zero even slot. -/
def physicalHoldingClock (T : ℕ) (oddHolding evenHolding : Fin T → ℝ) : ℝ :=
  2 * (T : ℝ) + ∑ v, oddHolding v + ∑ v, evenHolding v

def oddCentered (T : ℕ) (oddHolding : Fin T → ℝ) : ℝ := ∑ v, (oddHolding v - 1)

def evenCentered (T : ℕ) (states : Fin T → State) (evenHolding : Fin T → ℝ) : ℝ :=
  ∑ v, (evenHolding v - evenPredictable (states v))

def predictableExcess (T : ℕ) (states : Fin T → State) : ℝ :=
  ∑ v, (evenPredictable (states v) - 1)

theorem physical_clock_centered_identity (T : ℕ) (states : Fin T → State)
    (oddHolding evenHolding : Fin T → ℝ) :
    physicalHoldingClock T oddHolding evenHolding - 4 * (T : ℝ) =
      oddCentered T oddHolding + evenCentered T states evenHolding + predictableExcess T states := by
  simp only [physicalHoldingClock, oddCentered, evenCentered, predictableExcess,
    Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

/-- Literal positive-level capped bias, with ordinary level one excluded
and charged by the source's boundary occupation payment. -/
def actualCapReward (k : ℕ) (p : State) : ℝ :=
  if p.level = 1 then 0 else cappedBias k (rawEmbed p)

def actualCapError (k : ℕ) (p : State) : ℝ := evenPredictable p - 1 - actualCapReward k p

theorem predictable_cap_identity (T k : ℕ) (states : Fin T → State) :
    predictableExcess T states = (∑ v, actualCapReward k (states v)) +
      ∑ v, actualCapError k (states v) := by
  simp only [predictableExcess, actualCapError, Finset.sum_sub_distrib]
  ring

theorem actualCapReward_abs_le (k : ℕ) (p : State) : |actualCapReward k p| ≤ (k : ℝ) + 1 := by
  unfold actualCapReward
  split_ifs
  · simp only [abs_zero]
    positivity
  · exact cappedBias_abs_le k (rawEmbed p)

/-- The source's seven payments are assembled before any asymptotic limit.
The predictable part consists of cap tail, boundary, lagged martingale,
low-level payment and predictable Cesaro-prefix sum. -/
theorem seven_payment_bound {R K T Wo We Cap Boundary Lag Low Prefix eps a endpoint : ℝ}
    (hclock : R - 2 * (K + 1) = Wo + We + Cap + Boundary + Lag + Low + Prefix)
    (hodd : |Wo| ≤ eps * T) (heven : |We| ≤ eps * T)
    (hcap : |Cap| ≤ (a + eps) * T) (hboundary : |Boundary| ≤ eps * T)
    (hlag : |Lag| ≤ eps * T) (hlow : |Low| ≤ eps * T + endpoint)
    (hprefix : |Prefix| ≤ eps * T) :
    |R - 2 * (K + 1)| ≤ (7 * eps + a) * T + endpoint := by
  have habs : |Wo + We + Cap + Boundary + Lag + Low + Prefix| ≤
      |Wo| + |We| + |Cap| + |Boundary| + |Lag| + |Low| + |Prefix| := by
    calc
      _ ≤ |Wo + We + Cap + Boundary + Lag + Low| + |Prefix| := abs_add_le _ _
      _ ≤ |Wo + We + Cap + Boundary + Lag| + |Low| + |Prefix| := by
        linarith [abs_add_le (Wo + We + Cap + Boundary + Lag) Low]
      _ ≤ |Wo + We + Cap + Boundary| + |Lag| + |Low| + |Prefix| := by
        linarith [abs_add_le (Wo + We + Cap + Boundary) Lag]
      _ ≤ |Wo + We + Cap| + |Boundary| + |Lag| + |Low| + |Prefix| := by
        linarith [abs_add_le (Wo + We + Cap) Boundary]
      _ ≤ |Wo + We| + |Cap| + |Boundary| + |Lag| + |Low| + |Prefix| := by
        linarith [abs_add_le (Wo + We) Cap]
      _ ≤ _ := by linarith [abs_add_le Wo We]
  rw [hclock]
  linarith

theorem source_relative_clock_bound {R K T Wo We Cap Boundary Lag Low Prefix eps a endpoint q : ℝ}
    (hclock : R - 2 * (K + 1) = Wo + We + Cap + Boundary + Lag + Low + Prefix)
    (hodd : |Wo| ≤ eps * T) (heven : |We| ≤ eps * T)
    (hcap : |Cap| ≤ (a + eps) * T) (hboundary : |Boundary| ≤ eps * T)
    (hlag : |Lag| ≤ eps * T) (hlow : |Low| ≤ eps * T + endpoint)
    (hprefix : |Prefix| ≤ eps * T) (hT : 0 ≤ T) (hK : 0 ≤ K) (hTK : T ≤ K)
    (heps : 0 ≤ eps) (ha : a ≤ eps) (hend : endpoint ≤ eps * K)
    (hq : 9 * eps ≤ q) : |R - 2 * (K + 1)| ≤ q * K := by
  have h := seven_payment_bound hclock hodd heven hcap hboundary hlag hlow hprefix
  have hcoef := mul_le_mul_of_nonneg_right (show 7 * eps + a ≤ 8 * eps by linarith) hT
  have ht := mul_le_mul_of_nonneg_left hTK (show 0 ≤ 8 * eps by linarith)
  have hqK := mul_le_mul_of_nonneg_right hq hK
  linarith

/-- Exact event cover: each source payment keeps its own exceptional event.
This does not assert any exceptional-event decay as a premise for the clock. -/
theorem relative_bad_event_subset {Ω : Type*}
    (R K T Wo We Cap Boundary Lag Low Prefix : Ω → ℝ) (eps a endpoint q : ℝ)
    (Good : Set Ω)
    (hclock : ∀ w ∈ Good, R w - 2 * (K w + 1) =
      Wo w + We w + Cap w + Boundary w + Lag w + Low w + Prefix w)
    (hscales : ∀ w ∈ Good, 0 ≤ T w ∧ 0 ≤ K w ∧ T w ≤ K w ∧ endpoint ≤ eps * K w)
    (heps : 0 ≤ eps) (ha : a ≤ eps) (hq : 9 * eps ≤ q) :
    {w | w ∈ Good ∧ q * K w < |R w - 2 * (K w + 1)|} ⊆
      {w | eps * T w < |Wo w|} ∪ {w | eps * T w < |We w|} ∪
        {w | (a + eps) * T w < |Cap w|} ∪ {w | eps * T w < |Boundary w|} ∪
          {w | eps * T w < |Lag w|} ∪ {w | eps * T w + endpoint < |Low w|} ∪
            {w | eps * T w < |Prefix w|} := by
  intro w hw
  by_contra hbad
  have hodd : |Wo w| ≤ eps * T w := by
    by_contra h
    have hh := lt_of_not_ge h
    apply hbad
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have heven : |We w| ≤ eps * T w := by
    by_contra h
    have hh := lt_of_not_ge h
    apply hbad
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have hcap : |Cap w| ≤ (a + eps) * T w := by
    by_contra h
    have hh := lt_of_not_ge h
    apply hbad
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have hboundary : |Boundary w| ≤ eps * T w := by
    by_contra h
    have hh := lt_of_not_ge h
    apply hbad
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have hlag : |Lag w| ≤ eps * T w := by
    by_contra h
    have hh := lt_of_not_ge h
    apply hbad
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have hlow : |Low w| ≤ eps * T w + endpoint := by
    by_contra h
    have hh := lt_of_not_ge h
    apply hbad
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    tauto
  have hprefix : |Prefix w| ≤ eps * T w := by
    by_contra h
    have hh := lt_of_not_ge h
    apply hbad
    simp only [Set.mem_union, Set.mem_ofPred_eq]
    tauto
  obtain ⟨hT, hK, hTK, hend⟩ := hscales w hw.1
  have h := source_relative_clock_bound (hclock w hw.1) hodd heven hcap hboundary
    hlag hlow hprefix hT hK hTK heps ha hend hq
  exact (not_lt_of_ge h) hw.2

end
end Collatz.N04RelativeClockAssembly
