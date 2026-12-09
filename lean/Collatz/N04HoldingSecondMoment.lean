import Collatz.N04ClockControl
import Collatz.ShortcutPairBinary
import Collatz.N04HoldingMean

/-!
# Literal horizontal holding second moments

`holdingSecondMoment n z` is the squared holding count through `n` fair raw
bits, stopped at its first odd offset. The augmented-count expectation
identities establish its meaning as a moment of the actual raw rows.
Uniform bounds are supplied by the checked horizontal mean, rather than
postulating a variance estimate or bounding the whole excursion by `n²`.
-/

namespace Collatz.N04HoldingSecondMoment

noncomputable section

open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04OddHolding
open Collatz.N04HoldingContinuityTransfer Collatz.N04IntegerHoldingTransfer
open Collatz.N04ClockControl
open MeasureTheory Filter
open scoped ENNReal

local instance secondMomentMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance secondMomentBorelZ2 : BorelSpace Z2 := ⟨rfl⟩

/-- Literal finite-horizon second moment, with terminal odd-offset holding
equal to zero. The `2*mean_child` term is essential. -/
def holdingSecondMoment : ℕ → RawState → ℝ
  | 0, _ => 0
  | n + 1, z => if parityP z.2 then 0 else
      1 + (2 * holdingCost n (raw0 z) + holdingSecondMoment n (raw0 z) +
        2 * holdingCost n (raw1 z) + holdingSecondMoment n (raw1 z)) / 2

theorem holdingSecondMoment_of_odd (n : ℕ) (z : RawState) (hz : parityP z.2 = true) :
    holdingSecondMoment n z = 0 := by
  cases n <;> simp [holdingSecondMoment, hz]

theorem holdingSecondMoment_nonneg (n : ℕ) (z : RawState) :
    0 ≤ holdingSecondMoment n z := by
  induction n generalizing z with
  | zero => exact le_rfl
  | succ n ih =>
    cases h : parityP z.2
    · simp only [holdingSecondMoment, h, Bool.false_eq_true, ite_false]
      linarith [ih (raw0 z), ih (raw1 z), holdingCost_nonneg n (raw0 z),
        holdingCost_nonneg n (raw1 z)]
    · simp only [holdingSecondMoment, h, ite_true, le_refl]

theorem holdingSecondMoment_le_succ (n : ℕ) (z : RawState) :
    holdingSecondMoment n z ≤ holdingSecondMoment (n + 1) z := by
  induction n generalizing z with
  | zero => exact holdingSecondMoment_nonneg 1 z
  | succ n ih =>
    cases hp : parityP z.2
    · rw [holdingSecondMoment, holdingSecondMoment]
      simp only [hp, Bool.false_eq_true, ite_false]
      linarith [ih (raw0 z), ih (raw1 z), holdingCost_le_succ n (raw0 z),
        holdingCost_le_succ n (raw1 z)]
    · simp only [holdingSecondMoment, hp, ite_true, le_refl]

theorem holdingSecondMoment_mono (z : RawState) :
    Monotone (fun n => holdingSecondMoment n z) :=
  monotone_nat_of_le_succ (fun n => holdingSecondMoment_le_succ n z)

theorem continuous_holdingSecondMoment (n : ℕ) : Continuous (holdingSecondMoment n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact continuous_raw_if continuous_const
      (continuous_const.add (((((continuous_const.mul ((continuous_holdingCost n).comp
        continuous_raw0)).add (ih.comp continuous_raw0)).add
          (continuous_const.mul ((continuous_holdingCost n).comp continuous_raw1))).add
            (ih.comp continuous_raw1)).div_const 2))

/-- Increasing finite raw horizons define the full nonnegative moment.
This is the same monotone-limit convention as the checked holding mean. -/
def fullHoldingSecondMoment (z : RawState) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (holdingSecondMoment n z)

theorem measurable_fullHoldingSecondMoment : Measurable fullHoldingSecondMoment :=
  Measurable.iSup (fun n => (continuous_holdingSecondMoment n).measurable.ennreal_ofReal)

theorem fullHoldingSecondMoment_of_odd (z : RawState) (hz : parityP z.2 = true) :
    fullHoldingSecondMoment z = 0 := by
  simp only [fullHoldingSecondMoment, holdingSecondMoment_of_odd _ z hz,
    ENNReal.ofReal_zero, iSup_const]

/-- Accumulate the actual horizontal count while keeping odd-offset states
stopped. This is a deterministic update, driven by the same raw bit. -/
def countedHoldingStep (za : RawState × ℝ) (b : Bool) : RawState × ℝ :=
  if parityP za.1.2 then za else (rawStep b za.1, za.2 + 1)

theorem countedHolding_expect_first (n : ℕ) (z : RawState) (a : ℝ) :
    Binary.expect countedHoldingStep n Prod.snd (z, a) = a + holdingCost n z := by
  induction n generalizing z a with
  | zero => simp [holdingCost]
  | succ n ih =>
    cases hp : parityP z.2
    · simp only [Binary.expect_succ, Binary.avg, countedHoldingStep, hp,
        Bool.false_eq_true, ite_false, rawStep, ite_true, ih, holdingCost]
      ring
    · simp only [Binary.expect_succ, Binary.avg, countedHoldingStep, hp, ite_true,
        ih, holdingCost_of_odd n z hp, holdingCost, add_zero]
      ring

/-- The recurrence is the exact second moment of the literal fair count,
including all cross terms and the initial accumulated count. -/
theorem countedHolding_expect_second (n : ℕ) (z : RawState) (a : ℝ) :
    Binary.expect countedHoldingStep n (fun za => za.2 ^ 2) (z, a) =
      a ^ 2 + 2 * a * holdingCost n z + holdingSecondMoment n z := by
  induction n generalizing z a with
  | zero => simp [holdingCost, holdingSecondMoment]
  | succ n ih =>
    cases hp : parityP z.2
    · simp only [Binary.expect_succ, Binary.avg, countedHoldingStep, hp,
        Bool.false_eq_true, ite_false, rawStep, ite_true, ih, holdingCost,
        holdingSecondMoment]
      ring
    · simp only [Binary.expect_succ, Binary.avg, countedHoldingStep, hp, ite_true,
        ih, holdingCost_of_odd n z hp, holdingSecondMoment_of_odd n z hp,
        holdingCost, holdingSecondMoment, mul_zero, add_zero]
      ring

/-- Any uniform horizontal mean bound controls the second moment at the
same fixed level. Both child levels stay equal to `s` until the stop. -/
theorem holdingSecondMoment_le_twice_bound_mul_mean (s : Z2) {C : ℝ}
    (_hC : 0 ≤ C) (hmean : ∀ n D, holdingCost n (s, D) ≤ C) (n : ℕ) (D : Z2) :
    holdingSecondMoment n (s, D) ≤ 2 * C * holdingCost n (s, D) := by
  induction n generalizing D with
  | zero => simp [holdingSecondMoment, holdingCost]
  | succ n ih =>
    cases hp : parityP D
    · have h0 := ih (raw0 (s, D)).2
      have h1 := ih (raw1 (s, D)).2
      have hz0 : raw0 (s, D) = (s, (raw0 (s, D)).2) := by
        rw [raw0_even s D hp]
      have hz1 : raw1 (s, D) = (s, (raw1 (s, D)).2) := by
        rw [raw1_even s D hp]
      rw [← hz0] at h0
      rw [← hz1] at h1
      have hb := hmean (n + 1) D
      simp only [holdingCost, hp, Bool.false_eq_true, ite_false] at hb ⊢
      simp only [holdingSecondMoment, hp, Bool.false_eq_true, ite_false]
      nlinarith
    · rw [holdingSecondMoment_of_odd (n + 1) (s, D) hp,
        holdingCost_of_odd (n + 1) (s, D) hp]
      simp

/-- Uniform actual second moment at each positive integer level. -/
theorem holdingSecondMoment_integer_le (n s : ℕ) (D : Z2) (hs : 0 < s) :
    holdingSecondMoment n ((s : Z2), D) ≤
      2 * ((Valuation.levelExponent s : ℝ) + 1) ^ 2 := by
  have hmean : ∀ (n : ℕ) (D : Z2), holdingCost n ((s : Z2), D) ≤
      (Valuation.levelExponent s : ℝ) + 1 := by
    intro n E
    let q := n + 1
    let d : ℤ := ((dyadicResidue q E).val : ℤ)
    have hd : dyadicResidue q (d : Z2) = dyadicResidue q E := by
      simp [d, q]
    have hp : jointResidue (n + 1) ((s : Z2), (d : Z2)) =
        jointResidue (n + 1) ((s : Z2), E) := by
      exact Prod.ext rfl hd
    rw [← holdingCost_jointPrecision n _ _ hp]
    exact holdingCost_integer_uniform n s d hs
  have h := holdingSecondMoment_le_twice_bound_mul_mean (s : Z2)
    (by positivity) hmean n D
  have hm := mul_le_mul_of_nonneg_left (hmean n D)
    (by positivity : 0 ≤ 2 * ((Valuation.levelExponent s : ℝ) + 1))
  nlinarith

/-- Uniform compact good-level second moment, independently of the offset
and physical horizon. This is the corridor supplier for epoch iteration. -/
theorem holdingSecondMoment_compact_guard_le (n r : ℕ) (s D : Z2)
    (hs : ¬(2 : Z2) ^ r ∣ s) :
    holdingSecondMoment n (s, D) ≤ 2 * ((r : ℝ) + 2) ^ 2 := by
  have hm : ∀ n D, holdingCost n (s, D) ≤ (r : ℝ) + 2 :=
    fun n D => holdingCost_compact_guard_le n r s D hs
  have h := holdingSecondMoment_le_twice_bound_mul_mean s (by positivity) hm n D
  have h' := mul_le_mul_of_nonneg_left (hm n D)
    (by positivity : 0 ≤ 2 * ((r : ℝ) + 2))
  nlinarith

theorem holdingSecondMoment_odd_level_le_eight (n : ℕ) (s D : Z2)
    (hs : parityP s = true) : holdingSecondMoment n (s, D) ≤ 8 := by
  have hm : ∀ n D, holdingCost n (s, D) ≤ 2 :=
    fun n D => holdingCost_odd_level_le_two n s D hs
  have h := holdingSecondMoment_le_twice_bound_mul_mean s (by norm_num) hm n D
  linarith [hm n D]

theorem fullHoldingSecondMoment_integer_le (s : ℕ) (D : Z2) (hs : 0 < s) :
    fullHoldingSecondMoment ((s : Z2), D) ≤
      ENNReal.ofReal (2 * ((Valuation.levelExponent s : ℝ) + 1) ^ 2) := by
  apply iSup_le
  intro n
  exact ENNReal.ofReal_le_ofReal (holdingSecondMoment_integer_le n s D hs)

theorem fullHoldingSecondMoment_compact_guard_le (r : ℕ) (s D : Z2)
    (hs : ¬(2 : Z2) ^ r ∣ s) :
    fullHoldingSecondMoment (s, D) ≤ ENNReal.ofReal (2 * ((r : ℝ) + 2) ^ 2) := by
  apply iSup_le
  intro n
  exact ENNReal.ofReal_le_ofReal (holdingSecondMoment_compact_guard_le n r s D hs)

/-- Exact even-entry odd-level geometric moments through horizon `n`. -/
def oddEvenMean : ℕ → ℝ
  | 0 => 0
  | n + 1 => 1 + oddEvenMean n / 2

def oddEvenSecond : ℕ → ℝ
  | 0 => 0
  | n + 1 => 1 + oddEvenMean n + oddEvenSecond n / 2

theorem holdingCost_odd_even_exact (n : ℕ) (s D : Z2)
    (hs : parityP s = true) (hD : parityP D = false) :
    holdingCost n (s, D) = oddEvenMean n := by
  induction n generalizing D with
  | zero => rfl
  | succ n ih =>
    rcases odd_level_children_split s D hs hD with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hz : raw0 (s, D) = (s, (raw0 (s, D)).2) := by rw [raw0_even s D hD]
      have he := ih (raw0 (s, D)).2 h0
      rw [← hz] at he
      simp only [holdingCost, hD, Bool.false_eq_true, ite_false,
        holdingCost_of_odd n _ h1, he, add_zero, oddEvenMean]
    · have hz : raw1 (s, D) = (s, (raw1 (s, D)).2) := by rw [raw1_even s D hD]
      have he := ih (raw1 (s, D)).2 h1
      rw [← hz] at he
      simp only [holdingCost, hD, Bool.false_eq_true, ite_false,
        holdingCost_of_odd n _ h0, he, zero_add, oddEvenMean]

theorem holdingSecondMoment_odd_even_exact (n : ℕ) (s D : Z2)
    (hs : parityP s = true) (hD : parityP D = false) :
    holdingSecondMoment n (s, D) = oddEvenSecond n := by
  induction n generalizing D with
  | zero => rfl
  | succ n ih =>
    rcases odd_level_children_split s D hs hD with ⟨h0, h1⟩ | ⟨h0, h1⟩
    · have hz : raw0 (s, D) = (s, (raw0 (s, D)).2) := by rw [raw0_even s D hD]
      have he := ih (raw0 (s, D)).2 h0
      have hm := holdingCost_odd_even_exact n s (raw0 (s, D)).2 hs h0
      rw [← hz] at he hm
      simp only [holdingSecondMoment, hD, Bool.false_eq_true, ite_false, he, hm,
        holdingCost_of_odd n _ h1, holdingSecondMoment_of_odd n _ h1,
        mul_zero, add_zero, oddEvenSecond]
      ring
    · have hz : raw1 (s, D) = (s, (raw1 (s, D)).2) := by rw [raw1_even s D hD]
      have he := ih (raw1 (s, D)).2 h1
      have hm := holdingCost_odd_even_exact n s (raw1 (s, D)).2 hs h1
      rw [← hz] at he hm
      simp only [holdingSecondMoment, hD, Bool.false_eq_true, ite_false, he, hm,
        holdingCost_of_odd n _ h0, holdingSecondMoment_of_odd n _ h0,
        mul_zero, zero_add, oddEvenSecond]
      ring

theorem oddEvenMean_formula (n : ℕ) :
    oddEvenMean n = 2 - 2 * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num [oddEvenMean]
  | succ n ih => rw [oddEvenMean, ih, pow_succ]; ring

theorem oddEvenSecond_formula (n : ℕ) :
    oddEvenSecond n = 6 - (4 * (n : ℝ) + 6) * (1 / 2 : ℝ) ^ n := by
  induction n with
  | zero => norm_num [oddEvenSecond]
  | succ n ih =>
    rw [oddEvenSecond, oddEvenMean_formula, ih, pow_succ]
    push_cast
    ring

theorem oddEvenMean_tendsto :
    Filter.Tendsto oddEvenMean Filter.atTop (nhds 2) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have h : Filter.Tendsto (fun n : ℕ => 2 - 2 * (1 / 2 : ℝ) ^ n)
      Filter.atTop (nhds (2 - 2 * 0)) :=
    tendsto_const_nhds.sub (tendsto_const_nhds.mul hp)
  have heq : oddEvenMean = (fun n : ℕ => 2 - 2 * (1 / 2 : ℝ) ^ n) :=
    funext oddEvenMean_formula
  rw [heq]
  simpa only [mul_zero, sub_zero] using h

theorem oddEvenSecond_tendsto :
    Filter.Tendsto oddEvenSecond Filter.atTop (nhds 6) := by
  have hp := tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hn := tendsto_self_mul_const_pow_of_lt_one
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
  have hterm : Filter.Tendsto (fun n : ℕ => (4 * (n : ℝ) + 6) * (1 / 2 : ℝ) ^ n)
      Filter.atTop (nhds 0) := by
    have hsum : Tendsto (fun n : ℕ => 4 * ((n : ℝ) * (1 / 2 : ℝ) ^ n) +
        6 * (1 / 2 : ℝ) ^ n) atTop (nhds ((4 : ℝ) * 0 + 6 * 0)) :=
      (tendsto_const_nhds.mul hn).add (tendsto_const_nhds.mul hp)
    have heq : (fun n : ℕ => (4 * (n : ℝ) + 6) * (1 / 2 : ℝ) ^ n) =
        (fun n : ℕ => 4 * ((n : ℝ) * (1 / 2 : ℝ) ^ n) + 6 * (1 / 2 : ℝ) ^ n) := by
      funext n
      ring
    rw [heq]
    simpa only [mul_zero, add_zero] using hsum
  have h : Filter.Tendsto (fun n : ℕ => 6 - (4 * (n : ℝ) + 6) * (1 / 2 : ℝ) ^ n)
      Filter.atTop (nhds (6 - 0)) := tendsto_const_nhds.sub hterm
  have heq : oddEvenSecond = (fun n : ℕ => 6 - (4 * (n : ℝ) + 6) * (1 / 2 : ℝ) ^ n) :=
    funext oddEvenSecond_formula
  rw [heq]
  simpa only [sub_zero] using h

/-- Exact untruncated odd-level even-entry mean and second moment, obtained
from actual finite horizons rather than an assumed geometric distribution. -/
theorem fullHoldingMean_odd_even_eq_two (s D : Z2)
    (hs : parityP s = true) (hD : parityP D = false) :
    Collatz.N04HoldingMean.holdingMean (s, D) = 2 := by
  unfold Collatz.N04HoldingMean.holdingMean
  have hm : Monotone (fun n => ENNReal.ofReal (holdingCost n (s, D))) :=
    fun i j hij => ENNReal.ofReal_le_ofReal (holdingCost_mono (s, D) hij)
  apply iSup_eq_of_tendsto hm
  have h : Tendsto (fun n => holdingCost n (s, D)) atTop (nhds 2) := by
    simpa only [holdingCost_odd_even_exact _ s D hs hD] using oddEvenMean_tendsto
  simpa only [ENNReal.ofReal_ofNat] using ENNReal.tendsto_ofReal h

theorem fullHoldingSecondMoment_odd_even_eq_six (s D : Z2)
    (hs : parityP s = true) (hD : parityP D = false) :
    fullHoldingSecondMoment (s, D) = 6 := by
  unfold fullHoldingSecondMoment
  have hm : Monotone (fun n => ENNReal.ofReal (holdingSecondMoment n (s, D))) :=
    fun i j hij => ENNReal.ofReal_le_ofReal (holdingSecondMoment_mono (s, D) hij)
  apply iSup_eq_of_tendsto hm
  have h : Tendsto (fun n => holdingSecondMoment n (s, D)) atTop (nhds 6) := by
    simpa only [holdingSecondMoment_odd_even_exact _ s D hs hD] using oddEvenSecond_tendsto
  simpa only [ENNReal.ofReal_ofNat] using ENNReal.tendsto_ofReal h

end
end Collatz.N04HoldingSecondMoment
