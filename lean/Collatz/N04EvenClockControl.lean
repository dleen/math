import Collatz.N04StoppedClockMartingale

/-!
# Actual even-holding remaining moments and compensation

The full remaining mean and second moment are the compiled moments of the
literal positive holding count. Their exact horizontal drift equations are
proved by increasing finite raw horizons. The even clock uses these actual
remaining means and pays the fair pre-direction even-landing mean; the final
level-one down direction has zero holding, retained inside the average.
-/

namespace Collatz.N04EvenClockControl

noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04OddHolding
open Collatz.N04HoldingMean Collatz.N04HoldingSecondMoment
open Collatz.N04HoldingContinuityTransfer Collatz.N04IntegerHoldingTransfer
open Collatz.N04ClockControl Collatz.N04ClockMartingale Collatz.N04EpochClockControl
open Collatz.N04StoppedHoldingMoments Collatz.N04StoppedClockMartingale
open scoped BigOperators NNReal ENNReal Classical

/-- State-dependent full positive holding mean and second moment. -/
def remainingMean (p : State) : ℝ := (fullPositiveHoldingMean p).toReal
def remainingSecond (p : State) : ℝ := (fullPositiveHoldingSecond p).toReal

theorem fullPositiveHoldingMean_le (p : State) :
    fullPositiveHoldingMean p ≤ ENNReal.ofReal ((Valuation.levelExponent p.level : ℝ) + 1) := by
  by_cases hp : p.level = 0
  · simp [fullPositiveHoldingMean, hp]
  · unfold fullPositiveHoldingMean
    rw [ite_eq_right hp]
    apply iSup_le
    intro n
    exact ENNReal.ofReal_le_ofReal (holdingCost_integer_uniform n p.level p.offset (Nat.pos_of_ne_zero hp))

theorem fullPositiveHoldingSecond_le (p : State) :
    fullPositiveHoldingSecond p ≤ ENNReal.ofReal (2 * ((Valuation.levelExponent p.level : ℝ) + 1) ^ 2) := by
  by_cases hp : p.level = 0
  · simp [fullPositiveHoldingSecond, hp]
  · unfold fullPositiveHoldingSecond
    rw [ite_eq_right hp]
    exact fullHoldingSecondMoment_integer_le p.level (p.offset : Z2) (Nat.pos_of_ne_zero hp)

theorem fullPositiveHoldingMean_ne_top (p : State) : fullPositiveHoldingMean p ≠ ∞ :=
  ne_of_lt ((fullPositiveHoldingMean_le p).trans_lt ENNReal.ofReal_lt_top)

theorem fullPositiveHoldingSecond_ne_top (p : State) : fullPositiveHoldingSecond p ≠ ∞ :=
  ne_of_lt ((fullPositiveHoldingSecond_le p).trans_lt ENNReal.ofReal_lt_top)

theorem remainingMean_nonneg (p : State) : 0 ≤ remainingMean p := ENNReal.toReal_nonneg

theorem remainingSecond_nonneg (p : State) : 0 ≤ remainingSecond p := ENNReal.toReal_nonneg

theorem positiveMean_tendsto (p : State) :
    Tendsto (fun n => positiveHoldingMean n p) atTop (nhds (remainingMean p)) := by
  by_cases hp : p.level = 0
  · simp [positiveHoldingMean, remainingMean, fullPositiveHoldingMean, hp]
  · have hm : Monotone (fun n => ENNReal.ofReal (holdingCost n (rawEmbed p))) :=
      fun i j hij => ENNReal.ofReal_le_ofReal (holdingCost_mono _ hij)
    have hfinite : (⨆ n, ENNReal.ofReal (holdingCost n (rawEmbed p))) ≠ ∞ := by
      simpa only [fullPositiveHoldingMean, hp, ite_false, holdingMean] using fullPositiveHoldingMean_ne_top p
    have ht := (ENNReal.tendsto_toReal hfinite).comp (tendsto_atTop_iSup hm)
    simpa only [Function.comp_def, positiveHoldingMean, remainingMean, fullPositiveHoldingMean, hp, ite_false,
      holdingMean, ENNReal.toReal_ofReal (holdingCost_nonneg _ _)] using ht

theorem positiveSecond_tendsto (p : State) :
    Tendsto (fun n => positiveHoldingSecond n p) atTop (nhds (remainingSecond p)) := by
  by_cases hp : p.level = 0
  · simp [positiveHoldingSecond, remainingSecond, fullPositiveHoldingSecond, hp]
  · have hm : Monotone (fun n => ENNReal.ofReal (holdingSecondMoment n (rawEmbed p))) :=
      fun i j hij => ENNReal.ofReal_le_ofReal (holdingSecondMoment_mono _ hij)
    have hfinite : (⨆ n, ENNReal.ofReal (holdingSecondMoment n (rawEmbed p))) ≠ ∞ := by
      simpa only [fullPositiveHoldingSecond, hp, ite_false, fullHoldingSecondMoment] using fullPositiveHoldingSecond_ne_top p
    have ht := (ENNReal.tendsto_toReal hfinite).comp (tendsto_atTop_iSup hm)
    simpa only [Function.comp_def, positiveHoldingSecond, remainingSecond, fullPositiveHoldingSecond, hp, ite_false,
      fullHoldingSecondMoment, ENNReal.toReal_ofReal (holdingSecondMoment_nonneg _ _)] using ht

theorem holdingSecondMoment_sq_mean_le (n : ℕ) (z : RawState) :
    holdingCost n z ^ 2 ≤ holdingSecondMoment n z := by
  induction n generalizing z with
  | zero => simp [holdingCost, holdingSecondMoment]
  | succ n ih =>
    cases hp : parityP z.2
    · rw [holdingCost, holdingSecondMoment]
      simp only [hp, Bool.false_eq_true, ite_false]
      nlinarith [ih (raw0 z), ih (raw1 z), sq_nonneg (holdingCost n (raw0 z) - holdingCost n (raw1 z))]
    · simp [holdingCost, holdingSecondMoment, hp]

theorem remaining_variance_nonneg (p : State) : 0 ≤ remainingSecond p - remainingMean p ^ 2 := by
  have ht := (positiveSecond_tendsto p).sub ((positiveMean_tendsto p).pow 2)
  apply ge_of_tendsto ht
  exact Eventually.of_forall (fun n => by
    by_cases hp : p.level = 0
    · simp [positiveHoldingMean, positiveHoldingSecond, hp]
    · simp only [positiveHoldingMean, positiveHoldingSecond, hp, ite_false]
      exact sub_nonneg.mpr (holdingSecondMoment_sq_mean_le n (rawEmbed p)))

theorem positive_horizontal_mean_step (n : ℕ) (p : State)
    (hp : 0 < p.level) (hd : p.offset % 2 = 0) :
    positiveHoldingMean (n + 1) p = 1 +
      (positiveHoldingMean n (advance p false) + positiveHoldingMean n (advance p true)) / 2 := by
  have hpar : parityP (p.offset : Z2) = false := by rw [parityP_intCast]; exact parityZ_eq_false hd
  have hl (b : Bool) : (advance p b).level = p.level := by
    rcases p with ⟨s, D⟩
    cases b <;> simp_all [advance]
  have h0 := rawStep_rawEmbed p false hp
  have h1 := rawStep_rawEmbed p true hp
  simp only [rawStep, Bool.false_eq_true, ite_false, ite_true] at h0 h1
  have he : p.level ≠ 0 := Nat.ne_of_gt hp
  simp only [positiveHoldingMean, he, hl, ite_false]
  rw [holdingCost]
  simp only [rawEmbed, hpar, Bool.false_eq_true, ite_false]
  change 1 + (holdingCost n (raw0 (rawEmbed p)) + holdingCost n (raw1 (rawEmbed p))) / 2 = _
  rw [h0, h1]
  rfl

theorem positive_horizontal_second_step (n : ℕ) (p : State)
    (hp : 0 < p.level) (hd : p.offset % 2 = 0) :
    positiveHoldingSecond (n + 1) p = 1 +
      (2 * positiveHoldingMean n (advance p false) + positiveHoldingSecond n (advance p false) +
        2 * positiveHoldingMean n (advance p true) + positiveHoldingSecond n (advance p true)) / 2 := by
  have hpar : parityP (p.offset : Z2) = false := by rw [parityP_intCast]; exact parityZ_eq_false hd
  have hl (b : Bool) : (advance p b).level = p.level := by
    rcases p with ⟨s, D⟩
    cases b <;> simp_all [advance]
  have h0 := rawStep_rawEmbed p false hp
  have h1 := rawStep_rawEmbed p true hp
  simp only [rawStep, Bool.false_eq_true, ite_false, ite_true] at h0 h1
  have he : p.level ≠ 0 := Nat.ne_of_gt hp
  simp only [positiveHoldingMean, positiveHoldingSecond, he, hl, ite_false]
  rw [holdingSecondMoment]
  simp only [rawEmbed, hpar, Bool.false_eq_true, ite_false]
  change 1 + (2 * holdingCost n (raw0 (rawEmbed p)) + holdingSecondMoment n (raw0 (rawEmbed p)) +
    2 * holdingCost n (raw1 (rawEmbed p)) + holdingSecondMoment n (raw1 (rawEmbed p))) / 2 = _
  rw [h0, h1]
  rfl

theorem remainingMean_horizontal_drift (p : State) (hp : 0 < p.level) (hd : p.offset % 2 = 0) :
    remainingMean p = 1 + (remainingMean (advance p false) + remainingMean (advance p true)) / 2 := by
  have hl := (positiveMean_tendsto p).comp (tendsto_add_atTop_nat 1)
  have hr := ((positiveMean_tendsto (advance p false)).add
    (positiveMean_tendsto (advance p true))).div_const 2 |>.const_add 1
  have heq : (fun n => positiveHoldingMean (n + 1) p) = fun n =>
      1 + (positiveHoldingMean n (advance p false) + positiveHoldingMean n (advance p true)) / 2 :=
    funext (fun n => positive_horizontal_mean_step n p hp hd)
  change Tendsto (fun n => positiveHoldingMean (n + 1) p) atTop (nhds (remainingMean p)) at hl
  rw [heq] at hl
  exact tendsto_nhds_unique hl hr

theorem remainingSecond_horizontal_drift (p : State) (hp : 0 < p.level) (hd : p.offset % 2 = 0) :
    remainingSecond p = 1 +
      (2 * remainingMean (advance p false) + remainingSecond (advance p false) +
        2 * remainingMean (advance p true) + remainingSecond (advance p true)) / 2 := by
  have hl := (positiveSecond_tendsto p).comp (tendsto_add_atTop_nat 1)
  have hr : Tendsto (fun n => 1 +
      (2 * positiveHoldingMean n (advance p false) + positiveHoldingSecond n (advance p false) +
        2 * positiveHoldingMean n (advance p true) + positiveHoldingSecond n (advance p true)) / 2)
      atTop (nhds (1 +
      (2 * remainingMean (advance p false) + remainingSecond (advance p false) +
        2 * remainingMean (advance p true) + remainingSecond (advance p true)) / 2)) :=
    (((((positiveMean_tendsto (advance p false)).const_mul 2).add
      (positiveSecond_tendsto (advance p false))).add
      ((positiveMean_tendsto (advance p true)).const_mul 2)).add
        (positiveSecond_tendsto (advance p true))).div_const 2 |>.const_add 1
  have heq := funext (fun n => positive_horizontal_second_step n p hp hd)
  change Tendsto (fun n => positiveHoldingSecond (n + 1) p) atTop (nhds (remainingSecond p)) at hl
  rw [heq] at hl
  exact tendsto_nhds_unique hl hr

/-- Even holding is zero at positive odd levels and at the terminal boundary. -/
def evenRemaining (p : State) : ℝ := if p.level % 2 = 0 then remainingMean p else 0

def evenRemainingSecond (p : State) : ℝ := if p.level % 2 = 0 then remainingSecond p else 0

def evenHold (p : State) : ℕ :=
  if 0 < p.level ∧ p.level % 2 = 0 ∧ p.offset % 2 = 0 then 1 else 0

def evenEntry (p : State) : Prop := p.level % 2 = 1 ∧ p.offset % 2 ≠ 0

def evenPredictable (p : State) : ℝ :=
  if evenEntry p then (evenRemaining (advance p false) + evenRemaining (advance p true)) / 2 else 0

theorem remainingMean_boundary (p : State) (hp : p.level = 0) : remainingMean p = 0 := by
  simp [remainingMean, fullPositiveHoldingMean, hp]

theorem remainingMean_odd_offset (p : State) (hd : p.offset % 2 ≠ 0) : remainingMean p = 0 := by
  have hpar : parityP (p.offset : Z2) = true := by rw [parityP_intCast]; exact parityZ_eq_true hd
  rw [remainingMean, fullPositiveHoldingMean_of_odd_offset p hpar]
  simp

theorem evenRemaining_nonneg (p : State) : 0 ≤ evenRemaining p := by
  unfold evenRemaining
  split_ifs
  · exact remainingMean_nonneg p
  · exact le_refl 0

theorem remainingSecond_boundary (p : State) (hp : p.level = 0) : remainingSecond p = 0 := by
  simp [remainingSecond, fullPositiveHoldingSecond, hp]

theorem remainingSecond_odd_offset (p : State) (hd : p.offset % 2 ≠ 0) : remainingSecond p = 0 := by
  have hpar : parityP (p.offset : Z2) = true := by rw [parityP_intCast]; exact parityZ_eq_true hd
  rw [remainingSecond, fullPositiveHoldingSecond_of_odd_offset p hpar]
  simp

def evenVariance (p : State) : ℝ := evenRemainingSecond p - evenRemaining p ^ 2

theorem evenVariance_nonneg (p : State) : 0 ≤ evenVariance p := by
  unfold evenVariance evenRemainingSecond evenRemaining
  split_ifs
  · exact remaining_variance_nonneg p
  · simp

def evenVariation (p : State) : ℝ := if evenEntry p then
  (evenRemainingSecond (advance p false) + evenRemainingSecond (advance p true)) / 2 -
    evenPredictable p ^ 2 else 0

theorem evenVariation_nonneg (p : State) : 0 ≤ evenVariation p := by
  by_cases hp : evenEntry p
  · have h0 := evenVariance_nonneg (advance p false)
    have h1 := evenVariance_nonneg (advance p true)
    unfold evenVariation evenPredictable
    rw [ite_eq_left hp, ite_eq_left hp]
    unfold evenVariance at h0 h1
    nlinarith [sq_nonneg (evenRemaining (advance p false) - evenRemaining (advance p true))]
  · simp [evenVariation, hp]

theorem evenPredictable_eq_actual_landingMean (p : State)
    (hs : p.level % 2 = 1) (hd : p.offset % 2 ≠ 0) :
    evenPredictable p = (fullOddLandingMean p).toReal := by
  have hp : 0 < p.level := by omega
  have hl0 : (advance p false).level % 2 = 0 := by
    rw [Collatz.ShortcutPair.Holding.advance_level_odd_false hd]
    omega
  have hl1 : (advance p true).level % 2 = 0 := by
    rw [Collatz.ShortcutPair.Holding.advance_level_odd_true hp hd]
    omega
  have he : evenEntry p := ⟨hs, hd⟩
  simp only [evenPredictable, he, ite_true,
    evenRemaining, hl0, hl1, remainingMean, fullOddLandingMean,
    ENNReal.toReal_mul, ENNReal.toReal_add (fullPositiveHoldingMean_ne_top _)
      (fullPositiveHoldingMean_ne_top _), ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  ring

theorem evenRemaining_of_even (p : State) (hs : p.level % 2 = 0) : evenRemaining p = remainingMean p :=
  ite_eq_left hs

theorem evenRemainingSecond_of_even (p : State) (hs : p.level % 2 = 0) :
    evenRemainingSecond p = remainingSecond p := ite_eq_left hs

theorem evenRemaining_of_odd (p : State) (hs : p.level % 2 = 1) : evenRemaining p = 0 := by
  apply ite_eq_right
  omega

theorem evenRemainingSecond_of_odd (p : State) (hs : p.level % 2 = 1) : evenRemainingSecond p = 0 := by
  apply ite_eq_right
  omega

theorem evenHold_of_not_horizontal (p : State)
    (hp : ¬(0 < p.level ∧ p.level % 2 = 0 ∧ p.offset % 2 = 0)) : evenHold p = 0 :=
  ite_eq_right hp

theorem evenChildren_odd (p : State) (hs : p.level % 2 = 0) (hd : p.offset % 2 ≠ 0) :
    (advance p false).level % 2 = 1 ∧ (advance p true).level % 2 = 1 := by
  obtain ⟨_, _, h0, h1, _⟩ := actual_odd_landing_structure p hs hd
  exact ⟨(levelParity_iff _).mp h0, (levelParity_iff _).mp h1⟩

/-- The exact compensation equation on every canonical state, including the
last down direction's zero mean and the initial zero-level departure. -/
theorem evenRemaining_drift (p : State) :
    (evenHold p : ℝ) - evenPredictable p +
      (evenRemaining (advance p false) + evenRemaining (advance p true)) / 2 = evenRemaining p := by
  by_cases hd : p.offset % 2 = 0
  · have hl (b : Bool) : (advance p b).level = p.level :=
      Collatz.ShortcutPair.Holding.advance_level_even hd b
    by_cases hs : p.level % 2 = 0
    · by_cases hp : p.level = 0
      · have hm0 := remainingMean_boundary (advance p false) (by rw [hl false]; exact hp)
        have hm1 := remainingMean_boundary (advance p true) (by rw [hl true]; exact hp)
        simp [evenHold, evenPredictable, evenEntry, evenRemaining, hp, hd, hl,
          remainingMean_boundary p hp, hm0, hm1]
      · have hh := remainingMean_horizontal_drift p (Nat.pos_of_ne_zero hp) hd
        simpa [evenHold, evenPredictable, evenEntry, evenRemaining, hs, hd, hl,
          Nat.pos_of_ne_zero hp] using hh.symm
    · simp [evenHold, evenPredictable, evenEntry, evenRemaining, hs, hd, hl]
  · by_cases hs : p.level % 2 = 1
    · have he : evenEntry p := ⟨hs, hd⟩
      have hh : evenHold p = 0 := evenHold_of_not_horizontal p (by omega)
      rw [hh, evenPredictable, ite_eq_left he, evenRemaining_of_odd p hs]
      norm_num
    · have hseven : p.level % 2 = 0 := by omega
      obtain ⟨hl0, hl1⟩ := evenChildren_odd p hseven hd
      rw [evenRemaining_of_odd _ hl0, evenRemaining_of_odd _ hl1,
        evenRemaining_of_even p hseven, remainingMean_odd_offset p hd]
      simp [evenHold, evenPredictable, evenEntry, hd, hseven]

theorem evenSecond_drift (p : State) :
    evenRemainingSecond p + (if evenEntry p then
      (evenRemainingSecond (advance p false) + evenRemainingSecond (advance p true)) / 2 else 0) =
      (evenHold p : ℝ) + 2 * (evenHold p : ℝ) *
        ((evenRemaining (advance p false) + evenRemaining (advance p true)) / 2) +
          (evenRemainingSecond (advance p false) + evenRemainingSecond (advance p true)) / 2 := by
  by_cases hd : p.offset % 2 = 0
  · have hl (b : Bool) : (advance p b).level = p.level :=
      Collatz.ShortcutPair.Holding.advance_level_even hd b
    by_cases hs : p.level % 2 = 0
    · by_cases hp : p.level = 0
      · have hq0 := remainingSecond_boundary (advance p false) (by rw [hl false]; exact hp)
        have hq1 := remainingSecond_boundary (advance p true) (by rw [hl true]; exact hp)
        simp [evenRemainingSecond, evenRemaining, evenHold, evenEntry, hp, hd, hl,
          remainingSecond_boundary p hp, hq0, hq1]
      · have hq := remainingSecond_horizontal_drift p (Nat.pos_of_ne_zero hp) hd
        simp [evenRemainingSecond, evenRemaining, evenHold, evenEntry,
          hs, hd, hl, Nat.pos_of_ne_zero hp]
        linarith
    · simp [evenRemainingSecond, evenRemaining, evenHold, evenEntry, hs, hd, hl]
  · by_cases hs : p.level % 2 = 1
    · simp [evenRemainingSecond, evenHold, evenEntry, hs, hd]
    · have hseven : p.level % 2 = 0 := by omega
      obtain ⟨hl0, hl1⟩ := evenChildren_odd p hseven hd
      rw [evenRemainingSecond_of_odd _ hl0, evenRemainingSecond_of_odd _ hl1,
        evenRemaining_of_odd _ hl0, evenRemaining_of_odd _ hl1,
        evenRemainingSecond_of_even p hseven, remainingSecond_odd_offset p hd]
      simp [evenHold, evenEntry, hd, hseven]

/-- A complete even holding grants exactly its state-dependent conditional
variance. The remaining variance is paid at every unfinished raw endpoint. -/
theorem even_variance_step (p : State) :
    ((evenHold p : ℝ) - evenPredictable p + evenRemaining (advance p false)) ^ 2 / 2 +
      evenVariance (advance p false) / 2 +
        ((evenHold p : ℝ) - evenPredictable p + evenRemaining (advance p true)) ^ 2 / 2 +
          evenVariance (advance p true) / 2 =
      evenRemaining p ^ 2 + evenVariance p + evenVariation p := by
  have hq := evenSecond_drift p
  have hr : (evenHold p : ℝ) ^ 2 = (evenHold p : ℝ) := by
    unfold evenHold
    split_ifs <;> norm_num
  by_cases he : evenEntry p
  · have hs : p.level % 2 = 1 := he.1
    have hhold : evenHold p = 0 := evenHold_of_not_horizontal p (by omega)
    have hmean0 := evenRemaining_of_odd p hs
    have hsecond0 := evenRemainingSecond_of_odd p hs
    unfold evenVariance
    rw [hhold, hmean0, hsecond0]
    simp only [evenPredictable, evenVariation, he, ite_true, Nat.cast_zero]
    ring
  · simp only [he, ite_false, add_zero] at hq
    simp only [evenPredictable, he, ite_false, evenVariation]
    unfold evenVariance
    linear_combination -hq + hr

structure EvenClockState where
  state : State
  holdings : ℕ
  predictable : ℝ
  entries : ℕ
  variation : ℝ
  departure : Bool

def evenClockDone (m : ℕ) (c : EvenClockState) : Prop :=
  (c.departure = false ∧ c.state.level = 0) ∨
    (m ≤ c.entries ∧ evenRemaining c.state = 0)

def evenEntryCount (p : State) : ℕ := if evenEntry p then 1 else 0

def evenClockStep (m : ℕ) (c : EvenClockState) (b : Bool) : EvenClockState :=
  if evenClockDone m c then c else
    ⟨advance c.state b, c.holdings + evenHold c.state,
      c.predictable + evenPredictable c.state, c.entries + evenEntryCount c.state,
      c.variation + evenVariation c.state, false⟩

def evenClockValue (c : EvenClockState) : ℝ :=
  (c.holdings : ℝ) - c.predictable + evenRemaining c.state

def evenClockQuadratic (c : EvenClockState) : ℝ :=
  evenClockValue c ^ 2 + evenVariance c.state - c.variation

theorem evenClockValue_harmonic (m : ℕ) (c : EvenClockState) :
    Binary.avg (evenClockStep m) evenClockValue c = evenClockValue c := by
  by_cases hc : evenClockDone m c
  · simp only [Binary.avg, evenClockStep, hc, ite_true]
    ring
  · have hd := evenRemaining_drift c.state
    unfold Binary.avg evenClockStep evenClockValue
    simp only [hc, ite_false, Nat.cast_add]
    linarith

theorem evenClockQuadratic_harmonic (m : ℕ) (c : EvenClockState) :
    Binary.avg (evenClockStep m) evenClockQuadratic c = evenClockQuadratic c := by
  by_cases hc : evenClockDone m c
  · simp only [Binary.avg, evenClockStep, hc, ite_true]
    ring
  · have hmean := evenRemaining_drift c.state
    have hvar := even_variance_step c.state
    unfold Binary.avg evenClockStep evenClockQuadratic evenClockValue
    simp only [hc, ite_false, Nat.cast_add]
    linear_combination hvar +
      (2 * ((c.holdings : ℝ) - c.predictable)) * hmean

def evenClockInitial (d : ℤ) : EvenClockState := ⟨⟨0, d⟩, 0, 0, 0, 0, true⟩
def evenClock (m : ℕ) (d : ℤ) (n : ℕ) (Z : Tape) : ℝ :=
  evenClockValue (driverRun (evenClockStep m) n (evenClockInitial d) Z)

theorem evenClock_martingale (m : ℕ) (d : ℤ) :
    Martingale (evenClock m d) clockFiltration clockTapeLaw :=
  driver_harmonic_martingale (evenClockStep m) (evenClockInitial d) evenClockValue (evenClockValue_harmonic m)

/-- Actual finite-horizon centered variance equals accumulated entry grants
minus the unfinished even holding's remaining variance. -/
theorem evenClock_second_moment_identity (m : ℕ) (d : ℤ) (n : ℕ) :
    (∫ Z, evenClock m d n Z ^ 2 ∂clockTapeLaw) =
      Binary.expect (evenClockStep m) n (fun c => c.variation) (evenClockInitial d) -
        Binary.expect (evenClockStep m) n (fun c => evenVariance c.state) (evenClockInitial d) := by
  have h := expect_harmonic (evenClockStep m) evenClockQuadratic
    (evenClockQuadratic_harmonic m) n (evenClockInitial d)
  have hzero : evenClockQuadratic (evenClockInitial d) = 0 := by
    simp [evenClockQuadratic, evenClockInitial, evenClockValue, evenVariance,
      evenRemaining, evenRemainingSecond, remainingMean, remainingSecond,
      fullPositiveHoldingMean, fullPositiveHoldingSecond]
  rw [hzero] at h
  have hs : evenClockQuadratic = fun c =>
      (evenClockValue c ^ 2 + evenVariance c.state) - c.variation := rfl
  rw [hs, binary_expect_sub, Binary.expect_add] at h
  have hi := integral_driverRun (evenClockStep m) n (evenClockInitial d)
    (fun c => evenClockValue c ^ 2)
  change (∫ Z, evenClock m d n Z ^ 2 ∂clockTapeLaw) = _ at hi
  rw [hi]
  linarith

theorem evenClock_second_moment_le_grants (m : ℕ) (d : ℤ) (n : ℕ) :
    (∫ Z, evenClock m d n Z ^ 2 ∂clockTapeLaw) ≤
      Binary.expect (evenClockStep m) n (fun c => c.variation) (evenClockInitial d) := by
  rw [evenClock_second_moment_identity]
  have h := Binary.expect_nonneg (evenClockStep m) (fun c => evenVariance_nonneg c.state)
    n (evenClockInitial d)
  linarith

theorem evenClock_completed_holding_value (c : EvenClockState) (hc : evenRemaining c.state = 0) :
    evenClockValue c = (c.holdings : ℝ) - c.predictable := by rw [evenClockValue, hc, add_zero]

def entrySecondBudget (m : ℕ) : ℝ := 2 * ((Nat.log 2 (2 * m + 2) : ℝ) + 3) ^ 2

theorem entrySecondBudget_nonneg (m : ℕ) : 0 ≤ entrySecondBudget m := by
  unfold entrySecondBudget
  positivity

theorem remainingSecond_le_entryBudget (m : ℕ) (p : State) (hlevel : p.level ≤ 2 * m + 2) :
    remainingSecond p ≤ entrySecondBudget m := by
  by_cases hp : p.level = 0
  · rw [remainingSecond_boundary p hp]
    exact entrySecondBudget_nonneg m
  · have he := Valuation.levelExponent_le (Nat.pos_of_ne_zero hp)
    have hv : padicValNat 2 p.level ≤ Nat.log 2 p.level :=
      Nat.le_log_of_pow_le (by decide) (Nat.le_of_dvd (Nat.pos_of_ne_zero hp)
        ⟨Nat.divMaxPow p.level 2, by rw [Nat.mul_comm]; exact (Nat.divMaxPow_mul_pow_padicValNat 2 p.level).symm⟩)
    have hl := Nat.log_mono_right (b := 2) hlevel
    have heNat : Valuation.levelExponent p.level + 1 ≤ Nat.log 2 (2 * m + 2) + 3 := by omega
    have heR : (Valuation.levelExponent p.level : ℝ) + 1 ≤ (Nat.log 2 (2 * m + 2) : ℝ) + 3 := by
      exact_mod_cast heNat
    have hq := ENNReal.toReal_mono ENNReal.ofReal_ne_top (fullPositiveHoldingSecond_le p)
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ 2 * ((Valuation.levelExponent p.level : ℝ) + 1) ^ 2)] at hq
    have hs := pow_le_pow_left₀ (by positivity : 0 ≤ (Valuation.levelExponent p.level : ℝ) + 1) heR 2
    unfold remainingSecond entrySecondBudget
    linarith

theorem evenVariation_le_entryBudget (m : ℕ) (p : State) (hlevel : p.level ≤ 2 * m + 1) :
    evenVariation p ≤ entrySecondBudget m * (evenEntryCount p : ℝ) := by
  by_cases he : evenEntry p
  · have h0 := remainingSecond_le_entryBudget m (advance p false)
      ((Collatz.ShortcutPair.Holding.advance_level_le_succ p false).trans (by omega))
    have h1 := remainingSecond_le_entryBudget m (advance p true)
      ((Collatz.ShortcutPair.Holding.advance_level_le_succ p true).trans (by omega))
    have hQ (q : State) : evenRemainingSecond q ≤ remainingSecond q := by
      unfold evenRemainingSecond
      split_ifs
      · exact le_refl _
      · exact remainingSecond_nonneg q
    unfold evenVariation evenEntryCount
    rw [ite_eq_left he, ite_eq_left he]
    simp only [Nat.cast_one, mul_one]
    linarith [hQ (advance p false), hQ (advance p true), sq_nonneg (evenPredictable p)]
  · simp [evenVariation, evenEntryCount, he]

theorem evenClockStep_entries_le (m : ℕ) (c : EvenClockState) (hU : c.entries ≤ m) (b : Bool) :
    (evenClockStep m c b).entries ≤ m := by
  by_cases hd : evenClockDone m c
  · simp [evenClockStep, hd, hU]
  · by_cases he : evenEntry c.state
    · have hzero : evenRemaining c.state = 0 := by simp [evenRemaining, he.1]
      have hlt : c.entries < m := by
        by_contra h
        exact hd (Or.inr ⟨by omega, hzero⟩)
      simp only [evenClockStep, hd, ite_false, evenEntryCount, he, ite_true]
      omega
    · simpa only [evenClockStep, hd, ite_false, evenEntryCount, he, Nat.add_zero] using hU

/-- Actual level growth is paid by the number of odd-level directions already
seen. Horizontal holding never consumes an entry or changes its level. -/
theorem evenClockStep_level_bound (m : ℕ) (c : EvenClockState)
    (hL : c.state.level ≤ 2 * c.entries + c.state.level % 2) (b : Bool) :
    (evenClockStep m c b).state.level ≤
      2 * (evenClockStep m c b).entries + (evenClockStep m c b).state.level % 2 := by
  by_cases hdone : evenClockDone m c
  · simpa only [evenClockStep, hdone, ite_true] using hL
  · simp only [evenClockStep, hdone, ite_false]
    by_cases hd : c.state.offset % 2 = 0
    · have hl : (advance c.state b).level = c.state.level :=
        Collatz.ShortcutPair.Holding.advance_level_even hd b
      simpa only [hl, evenEntryCount, evenEntry, hd, ne_eq, not_true_eq_false,
        and_false, ite_false, Nat.add_zero] using hL
    · by_cases hs : c.state.level % 2 = 1
      · have hp : 0 < c.state.level := by omega
        have he : evenEntry c.state := ⟨hs, hd⟩
        rw [evenEntryCount, ite_eq_left he]
        cases b
        · rw [Collatz.ShortcutPair.Holding.advance_level_odd_false hd]
          omega
        · rw [Collatz.ShortcutPair.Holding.advance_level_odd_true hp hd]
          omega
      · have hseven : c.state.level % 2 = 0 := by omega
        simp only [evenEntryCount, evenEntry, hs, false_and, ite_false, Nat.add_zero]
        cases b
        · rw [Collatz.ShortcutPair.Holding.advance_level_odd_false hd]
          omega
        · by_cases hp : c.state.level = 0
          · have hl : (advance c.state true).level = 1 := by
              cases hstate : c.state with
              | mk s D =>
                rw [hstate] at hp hd
                change s = 0 at hp
                change D % 2 ≠ 0 at hd
                subst s
                simp [advance_odd_true_zero D hd]
            rw [hl]
            omega
          · rw [Collatz.ShortcutPair.Holding.advance_level_odd_true (Nat.pos_of_ne_zero hp) hd]
            omega

theorem evenClockStep_variation_bound (m : ℕ) (c : EvenClockState)
    (hU : c.entries ≤ m) (hL : c.state.level ≤ 2 * c.entries + c.state.level % 2)
    (hB : c.variation ≤ entrySecondBudget m * (c.entries : ℝ)) (b : Bool) :
    (evenClockStep m c b).variation ≤ entrySecondBudget m * ((evenClockStep m c b).entries : ℝ) := by
  by_cases hd : evenClockDone m c
  · simpa only [evenClockStep, hd, ite_true] using hB
  · have hl : c.state.level ≤ 2 * m + 1 := by omega
    have hg := evenVariation_le_entryBudget m c.state hl
    simp only [evenClockStep, hd, ite_false, Nat.cast_add]
    linarith

theorem expect_evenClock_variation_le (m n : ℕ) (c : EvenClockState)
    (hU : c.entries ≤ m) (hL : c.state.level ≤ 2 * c.entries + c.state.level % 2)
    (hB : c.variation ≤ entrySecondBudget m * (c.entries : ℝ)) :
    Binary.expect (evenClockStep m) n (fun c => c.variation) c ≤ entrySecondBudget m * (m : ℝ) := by
  induction n generalizing c with
  | zero =>
    have huR : (c.entries : ℝ) ≤ m := by exact_mod_cast hU
    exact hB.trans (mul_le_mul_of_nonneg_left huR (entrySecondBudget_nonneg m))
  | succ n ih =>
    have h0 := ih (evenClockStep m c false) (evenClockStep_entries_le m c hU false)
      (evenClockStep_level_bound m c hL false) (evenClockStep_variation_bound m c hU hL hB false)
    have h1 := ih (evenClockStep m c true) (evenClockStep_entries_le m c hU true)
      (evenClockStep_level_bound m c hL true) (evenClockStep_variation_bound m c hU hL hB true)
    simp only [Binary.expect_succ, Binary.avg]
    linarith

/-- Actual even-holding variance budget, uniform in physical horizon and
signed departure offset. No conditional-variance estimate is assumed. -/
theorem evenClock_second_moment_le (m : ℕ) (d : ℤ) (n : ℕ) :
    (∫ Z, evenClock m d n Z ^ 2 ∂clockTapeLaw) ≤ entrySecondBudget m * (m : ℝ) := by
  apply (evenClock_second_moment_le_grants m d n).trans
  apply expect_evenClock_variation_le m n (evenClockInitial d)
  · simp [evenClockInitial]
  · simp [evenClockInitial]
  · simp [evenClockInitial]

theorem evenClock_square_submartingale (m : ℕ) (d : ℤ) :
    Submartingale (fun n Z => ‖evenClock m d n Z‖ ^ 2) clockFiltration clockTapeLaw := by
  have hX := evenClock_martingale m d
  have hi (n : ℕ) : Integrable (fun Z => ‖evenClock m d n Z‖ ^ 2) clockTapeLaw := by
    simpa only [Real.norm_eq_abs, sq_abs, evenClock] using
      integrable_driverReward (evenClockStep m) n (evenClockInitial d) (fun c => evenClockValue c ^ 2)
  refine ⟨fun n => (hX.1 n).norm.pow 2, ?_, hi⟩
  intro i j hij
  have hint : Integrable (fun Z => ‖evenClock m d j Z‖ ^ (2 : ℝ)) clockTapeLaw := by
    simpa only [Real.rpow_two] using hi j
  have h := Integrable.norm_condExp_rpow_le (m := clockFiltration i)
    (f := evenClock m d j) (by norm_num : (1 : ℝ) ≤ 2) hint
  filter_upwards [h, hX.condExp_ae_eq hij] with Z hZ heq
  simpa only [Real.rpow_two, heq] using hZ

theorem evenClock_squared_maximal (m : ℕ) (d : ℤ) (eps : ℝ≥0) (N : ℕ) :
    (eps ^ 2) * clockTapeLaw {Z | ∃ n ≤ N, (eps : ℝ) ≤ |evenClock m d n Z|} ≤
      ENNReal.ofReal (entrySecondBudget m * (m : ℝ)) := by
  have hsub := evenClock_square_submartingale m d
  have hmax := maximal_ineq hsub (fun n Z => sq_nonneg _) (ε := eps ^ 2) N
  have heq : {Z | ((eps ^ 2 : ℝ≥0) : ℝ) ≤
      (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one (fun n => ‖evenClock m d n Z‖ ^ 2)} =
      {Z | ∃ n ≤ N, (eps : ℝ) ≤ |evenClock m d n Z|} := by
    ext Z
    simp only [Set.mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_range,
      Nat.lt_succ_iff, NNReal.coe_pow, Real.norm_eq_abs]
    constructor
    · rintro ⟨n, hn, hε⟩
      exact ⟨n, hn, (sq_le_sq₀ eps.property (abs_nonneg _)).mp hε⟩
    · rintro ⟨n, hn, hε⟩
      exact ⟨n, hn, (sq_le_sq₀ eps.property (abs_nonneg _)).mpr hε⟩
  rw [heq] at hmax
  have hi : Integrable (fun Z => ‖evenClock m d N Z‖ ^ 2) clockTapeLaw := by
    simpa only [Real.norm_eq_abs, sq_abs, evenClock] using
      integrable_driverReward (evenClockStep m) N (evenClockInitial d) (fun c => evenClockValue c ^ 2)
  have hle := (setIntegral_le_integral
    (s := {Z | ∃ n ≤ N, (eps : ℝ) ≤ |evenClock m d n Z|})
    hi (Eventually.of_forall (fun Z => sq_nonneg _))).trans
    (by simpa only [Real.norm_eq_abs, sq_abs] using evenClock_second_moment_le m d N)
  simpa only [ENNReal.coe_pow] using hmax.trans (ENNReal.ofReal_le_ofReal hle)

theorem evenClock_squared_maximal_all_raw (m : ℕ) (d : ℤ) (eps : ℝ≥0) :
    (eps ^ 2) * clockTapeLaw {Z | ∃ n, (eps : ℝ) ≤ |evenClock m d n Z|} ≤
      ENNReal.ofReal (entrySecondBudget m * (m : ℝ)) := by
  let A (N : ℕ) : Set Tape := {Z | ∃ n ≤ N, (eps : ℝ) ≤ |evenClock m d n Z|}
  have hm : Monotone A := by
    intro N M hNM Z hZ
    obtain ⟨n, hn, he⟩ := hZ
    exact ⟨n, hn.trans hNM, he⟩
  have heq : {Z | ∃ n, (eps : ℝ) ≤ |evenClock m d n Z|} = ⋃ N, A N := by
    ext Z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A]
    constructor
    · rintro ⟨n, he⟩
      exact ⟨n, n, le_rfl, he⟩
    · rintro ⟨N, n, _, he⟩
      exact ⟨n, he⟩
  rw [heq, hm.measure_iUnion, ENNReal.mul_iSup]
  apply iSup_le
  intro N
  exact evenClock_squared_maximal m d eps N

end
end Collatz.N04EvenClockControl
