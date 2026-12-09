import Collatz.N04HoldingSecondMoment
import Collatz.N04ExcursionProcess
import Collatz.PairEvenLandingMod8
import Collatz.N04StoppedStateLaw

/-!
# Actual odd-landing moments and terminal-zero holding convention

Fair averaging is performed before the actual direction bit. The two
canonical landings include the level-zero orientation swap on departure.
Positive holding is zero at a terminal boundary landing; the even-clock
consumer therefore retains the final down step rather than deleting it by
future conditioning.

The source's epoch-indexed martingale still needs the parent's entry-cut
conditional-law adapter. This file supplies its actual arithmetic moment
inputs, with mean one and centered second moment two at odd landings.
-/

namespace Collatz.N04EpochClockControl

noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04OddHolding
open Collatz.N04HoldingSecondMoment Collatz.N04ClockControl
open Collatz.N04IntegerHoldingTransfer Collatz.N04HoldingMean
open Collatz.N04ClockMartingale Collatz.N04ExcursionProcess
open scoped ENNReal

/-- Stop at the excursion boundary, before all later level-zero coasts. -/
def positiveHoldingMean (n : ℕ) (p : State) : ℝ :=
  if p.level = 0 then 0 else holdingCost n (rawEmbed p)

def positiveHoldingSecond (n : ℕ) (p : State) : ℝ :=
  if p.level = 0 then 0 else holdingSecondMoment n (rawEmbed p)

theorem positiveHolding_boundary (n : ℕ) (p : State) (hp : p.level = 0) :
    positiveHoldingMean n p = 0 ∧ positiveHoldingSecond n p = 0 := by
  simp [positiveHoldingMean, positiveHoldingSecond, hp]

/-- The final level-one down direction contributes zero even holding.
Its fair probability is retained in every direction average below. -/
theorem final_down_holding_zero (n : ℕ) (D : ℤ) (hD : D % 2 ≠ 0) :
    positiveHoldingMean n (advance ⟨1, D⟩ true) = 0 ∧
      positiveHoldingSecond n (advance ⟨1, D⟩ true) = 0 := by
  apply positiveHolding_boundary
  simp only [advance_odd_true_succ 0 D hD]

theorem positiveHolding_mean_second_bound (n : ℕ) (p : State) (hp : 0 < p.level) :
    positiveHoldingMean n p ≤ (Valuation.levelExponent p.level : ℝ) + 1 ∧
      positiveHoldingSecond n p ≤ 2 * ((Valuation.levelExponent p.level : ℝ) + 1) ^ 2 := by
  have hs : p.level ≠ 0 := by omega
  simp only [positiveHoldingMean, positiveHoldingSecond, hs, ite_false]
  constructor
  · exact holdingCost_integer_uniform n p.level p.offset hp
  · exact holdingSecondMoment_integer_le n p.level (p.offset : Z2) hp

theorem parityP_natCast_of_odd (s : ℕ) (hs : s % 2 = 1) : parityP (s : Z2) = true := by
  rw [← Int.cast_natCast, parityP_intCast]
  apply parityZ_eq_true
  have h : (s : ℤ) % 2 = 1 := by exact_mod_cast hs
  omega

/-- Opposite offset parities from an odd sum, including signed offsets. -/
theorem offset_parity_split_of_sum_odd (p q : State)
    (hsum : (p.offset + q.offset) % 2 = 1) :
    (parityP (p.offset : Z2) = false ∧ parityP (q.offset : Z2) = true) ∨
      (parityP (p.offset : Z2) = true ∧ parityP (q.offset : Z2) = false) := by
  rw [parityP_intCast, parityP_intCast]
  by_cases hp : p.offset % 2 = 0
  · exact Or.inl ⟨parityZ_eq_false hp, parityZ_eq_true (by omega)⟩
  · exact Or.inr ⟨parityZ_eq_true hp, parityZ_eq_false (by omega)⟩

/-- Literal odd landings: even predecessor levels inject one fair parity
bit. Departure uses the canonical swap row, not the compact down row. -/
theorem actual_odd_landing_structure (p : State)
    (hs : p.level % 2 = 0) (hD : p.offset % 2 ≠ 0) :
    0 < (advance p false).level ∧ 0 < (advance p true).level ∧
      parityP ((advance p false).level : Z2) = true ∧
      parityP ((advance p true).level : Z2) = true ∧
      ((parityP ((advance p false).offset : Z2) = false ∧
          parityP ((advance p true).offset : Z2) = true) ∨
        (parityP ((advance p false).offset : Z2) = true ∧
          parityP ((advance p true).offset : Z2) = false)) := by
  rcases p with ⟨s, D⟩
  change s % 2 = 0 at hs
  change D % 2 ≠ 0 at hD
  by_cases hz : s = 0
  · subst s
    rw [advance_odd_false 0 D hD, advance_odd_true_zero D hD]
    dsimp only [State.level, State.offset]
    have he0 := odd_false_offset_exact D hD
    have he1 := odd_true_zero_offset_exact D hD
    have hsum : (((3 * D + 1) / 2) + ((1 - 3 * D) / 2)) % 2 = 1 := by omega
    refine ⟨by omega, by omega, parityP_natCast_of_odd 1 (by decide),
      parityP_natCast_of_odd 1 (by decide), ?_⟩
    exact offset_parity_split_of_sum_odd ⟨1, (3 * D + 1) / 2⟩
      ⟨1, (1 - 3 * D) / 2⟩ hsum
  · obtain ⟨j, hj⟩ : ∃ j : ℕ, s = 2 * j + 2 := by
      exact ⟨s / 2 - 1, by omega⟩
    subst s
    rw [advance_odd_false (2 * j + 2) D hD,
      show 2 * j + 2 = (2 * j + 1) + 1 by omega,
      advance_odd_true_succ (2 * j + 1) D hD]
    dsimp only [State.level, State.offset]
    have hsum := Collatz.PairEvenLandingMod8.fresh_parity_even_level_direction j D
      (by omega : D % 2 = 1)
    refine ⟨by omega, by omega, parityP_natCast_of_odd _ (by omega),
      parityP_natCast_of_odd _ (by omega), ?_⟩
    exact offset_parity_split_of_sum_odd ⟨2 * j + 3, (3 * D + 1) / 2⟩
      ⟨2 * j + 1, (D - (3 : ℤ) ^ (2 * j + 1)) / 2⟩ hsum

def oddLandingMean (n : ℕ) (p : State) : ℝ :=
  (positiveHoldingMean n (advance p false) + positiveHoldingMean n (advance p true)) / 2

def oddLandingSecond (n : ℕ) (p : State) : ℝ :=
  (positiveHoldingSecond n (advance p false) + positiveHoldingSecond n (advance p true)) / 2

theorem positiveHoldingMean_of_odd_offset (n : ℕ) (p : State)
    (hD : parityP (p.offset : Z2) = true) : positiveHoldingMean n p = 0 := by
  unfold positiveHoldingMean
  split_ifs
  · rfl
  · exact holdingCost_of_odd n (rawEmbed p) hD

theorem positiveHoldingSecond_of_odd_offset (n : ℕ) (p : State)
    (hD : parityP (p.offset : Z2) = true) : positiveHoldingSecond n p = 0 := by
  unfold positiveHoldingSecond
  split_ifs
  · rfl
  · exact holdingSecondMoment_of_odd n (rawEmbed p) hD

theorem positiveHoldingMean_at_odd_even (n : ℕ) (p : State) (hp : 0 < p.level)
    (hs : parityP (p.level : Z2) = true) (hD : parityP (p.offset : Z2) = false) :
    positiveHoldingMean n p = oddEvenMean n := by
  rw [positiveHoldingMean, ite_eq_right (Nat.ne_of_gt hp)]
  exact holdingCost_odd_even_exact n (p.level : Z2) (p.offset : Z2) hs hD

theorem positiveHoldingSecond_at_odd_even (n : ℕ) (p : State) (hp : 0 < p.level)
    (hs : parityP (p.level : Z2) = true) (hD : parityP (p.offset : Z2) = false) :
    positiveHoldingSecond n p = oddEvenSecond n := by
  rw [positiveHoldingSecond, ite_eq_right (Nat.ne_of_gt hp)]
  exact holdingSecondMoment_odd_even_exact n (p.level : Z2) (p.offset : Z2) hs hD

/-- Exact finite-horizon mean before the direction bit. Half the directions
have zero holding; the other half have the odd-level geometric count. -/
theorem actual_odd_landing_mean (n : ℕ) (p : State)
    (hs : p.level % 2 = 0) (hD : p.offset % 2 ≠ 0) :
    oddLandingMean n p = oddEvenMean n / 2 := by
  obtain ⟨hpos0, hpos1, hs0, hs1, hsplit⟩ := actual_odd_landing_structure p hs hD
  unfold oddLandingMean
  rcases hsplit with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [positiveHoldingMean_at_odd_even n (advance p false) hpos0 hs0 h0,
      positiveHoldingMean_of_odd_offset n (advance p true) h1, add_zero]
  · rw [positiveHoldingMean_of_odd_offset n (advance p false) h0,
      positiveHoldingMean_at_odd_even n (advance p true) hpos1 hs1 h1, zero_add]

theorem actual_odd_landing_second (n : ℕ) (p : State)
    (hs : p.level % 2 = 0) (hD : p.offset % 2 ≠ 0) :
    oddLandingSecond n p = oddEvenSecond n / 2 := by
  obtain ⟨hpos0, hpos1, hs0, hs1, hsplit⟩ := actual_odd_landing_structure p hs hD
  unfold oddLandingSecond
  rcases hsplit with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [positiveHoldingSecond_at_odd_even n (advance p false) hpos0 hs0 h0,
      positiveHoldingSecond_of_odd_offset n (advance p true) h1, add_zero]
  · rw [positiveHoldingSecond_of_odd_offset n (advance p false) h0,
      positiveHoldingSecond_at_odd_even n (advance p true) hpos1 hs1 h1, zero_add]

theorem actual_odd_landing_mean_tendsto (p : State)
    (hs : p.level % 2 = 0) (hD : p.offset % 2 ≠ 0) :
    Tendsto (fun n => oddLandingMean n p) atTop (nhds 1) := by
  simpa only [actual_odd_landing_mean _ p hs hD, show (2 : ℝ) / 2 = 1 by norm_num] using
    oddEvenMean_tendsto.div_const 2

theorem actual_odd_landing_second_tendsto (p : State)
    (hs : p.level % 2 = 0) (hD : p.offset % 2 ≠ 0) :
    Tendsto (fun n => oddLandingSecond n p) atTop (nhds 3) := by
  simpa only [actual_odd_landing_second _ p hs hD, show (6 : ℝ) / 2 = 3 by norm_num] using
    oddEvenSecond_tendsto.div_const 2

/-- The actual conditional centered second moment for `holding-1`.
Its limit two is supplied from literal finite holding moments. -/
def oddLandingCenteredSecond (n : ℕ) (p : State) : ℝ :=
  oddLandingSecond n p - 2 * oddLandingMean n p + 1

theorem actual_odd_landing_centered_second_tendsto (p : State)
    (hs : p.level % 2 = 0) (hD : p.offset % 2 ≠ 0) :
    Tendsto (fun n => oddLandingCenteredSecond n p) atTop (nhds 2) := by
  have h : Tendsto (fun n => oddLandingSecond n p - 2 * oddLandingMean n p + 1)
      atTop (nhds ((3 : ℝ) - 2 * 1 + 1)) :=
    ((actual_odd_landing_second_tendsto p hs hD).sub
    (tendsto_const_nhds.mul (actual_odd_landing_mean_tendsto p hs hD))).add
      tendsto_const_nhds
  simpa only [oddLandingCenteredSecond, show (3 : ℝ) - 2 * 1 + 1 = 2 by norm_num] using h

/-- Full moments keep the same terminal-zero convention. -/
def fullPositiveHoldingMean (p : State) : ℝ≥0∞ :=
  if p.level = 0 then 0 else holdingMean (rawEmbed p)

def fullPositiveHoldingSecond (p : State) : ℝ≥0∞ :=
  if p.level = 0 then 0 else fullHoldingSecondMoment (rawEmbed p)

def fullOddLandingMean (p : State) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ * (fullPositiveHoldingMean (advance p false) +
    fullPositiveHoldingMean (advance p true))

def fullOddLandingSecond (p : State) : ℝ≥0∞ :=
  (2 : ℝ≥0∞)⁻¹ * (fullPositiveHoldingSecond (advance p false) +
    fullPositiveHoldingSecond (advance p true))

theorem fullPositiveHoldingMean_of_odd_offset (p : State)
    (hD : parityP (p.offset : Z2) = true) : fullPositiveHoldingMean p = 0 := by
  unfold fullPositiveHoldingMean
  split_ifs
  · rfl
  · exact holdingMean_of_odd (rawEmbed p) hD

theorem fullPositiveHoldingSecond_of_odd_offset (p : State)
    (hD : parityP (p.offset : Z2) = true) : fullPositiveHoldingSecond p = 0 := by
  unfold fullPositiveHoldingSecond
  split_ifs
  · rfl
  · exact fullHoldingSecondMoment_of_odd (rawEmbed p) hD

theorem fullPositiveHoldingMean_at_odd_even (p : State) (hp : 0 < p.level)
    (hs : parityP (p.level : Z2) = true) (hD : parityP (p.offset : Z2) = false) :
    fullPositiveHoldingMean p = 2 := by
  rw [fullPositiveHoldingMean, ite_eq_right (Nat.ne_of_gt hp)]
  exact fullHoldingMean_odd_even_eq_two (p.level : Z2) (p.offset : Z2) hs hD

theorem fullPositiveHoldingSecond_at_odd_even (p : State) (hp : 0 < p.level)
    (hs : parityP (p.level : Z2) = true) (hD : parityP (p.offset : Z2) = false) :
    fullPositiveHoldingSecond p = 6 := by
  rw [fullPositiveHoldingSecond, ite_eq_right (Nat.ne_of_gt hp)]
  exact fullHoldingSecondMoment_odd_even_eq_six (p.level : Z2) (p.offset : Z2) hs hD

/-- Exact full first and second moments before an actual odd landing,
including departure. These are suppliers for the entry-cut conditional law. -/
theorem actual_odd_landing_full_moments (p : State)
    (hs : p.level % 2 = 0) (hD : p.offset % 2 ≠ 0) :
    fullOddLandingMean p = 1 ∧ fullOddLandingSecond p = 3 := by
  obtain ⟨hpos0, hpos1, hs0, hs1, hsplit⟩ := actual_odd_landing_structure p hs hD
  unfold fullOddLandingMean fullOddLandingSecond
  rcases hsplit with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [fullPositiveHoldingMean_at_odd_even (advance p false) hpos0 hs0 h0,
      fullPositiveHoldingMean_of_odd_offset (advance p true) h1,
      fullPositiveHoldingSecond_at_odd_even (advance p false) hpos0 hs0 h0,
      fullPositiveHoldingSecond_of_odd_offset (advance p true) h1]
    constructor
    · simpa only [add_zero] using ENNReal.inv_mul_cancel
        (show (2 : ℝ≥0∞) ≠ 0 by norm_num)
        (show (2 : ℝ≥0∞) ≠ ⊤ by finiteness)
    · calc
        (2 : ℝ≥0∞)⁻¹ * (6 + 0) = (2 : ℝ≥0∞)⁻¹ * 6 := by rw [add_zero]
        _ = (2 : ℝ≥0∞)⁻¹ * (2 * 3) := by norm_num
        _ = ((2 : ℝ≥0∞)⁻¹ * 2) * 3 := by rw [mul_assoc]
        _ = 1 * 3 := by rw [ENNReal.inv_mul_cancel
          (show (2 : ℝ≥0∞) ≠ 0 by norm_num)
          (show (2 : ℝ≥0∞) ≠ ⊤ by finiteness)]
        _ = 3 := by rw [one_mul]
  · rw [fullPositiveHoldingMean_of_odd_offset (advance p false) h0,
      fullPositiveHoldingMean_at_odd_even (advance p true) hpos1 hs1 h1,
      fullPositiveHoldingSecond_of_odd_offset (advance p false) h0,
      fullPositiveHoldingSecond_at_odd_even (advance p true) hpos1 hs1 h1]
    constructor
    · simpa only [zero_add] using ENNReal.inv_mul_cancel
        (show (2 : ℝ≥0∞) ≠ 0 by norm_num)
        (show (2 : ℝ≥0∞) ≠ ⊤ by finiteness)
    · calc
        (2 : ℝ≥0∞)⁻¹ * (0 + 6) = (2 : ℝ≥0∞)⁻¹ * 6 := by rw [zero_add]
        _ = (2 : ℝ≥0∞)⁻¹ * (2 * 3) := by norm_num
        _ = ((2 : ℝ≥0∞)⁻¹ * 2) * 3 := by rw [mul_assoc]
        _ = 1 * 3 := by rw [ENNReal.inv_mul_cancel
          (show (2 : ℝ≥0∞) ≠ 0 by norm_num)
          (show (2 : ℝ≥0∞) ≠ ⊤ by finiteness)]
        _ = 3 := by rw [one_mul]

theorem actual_odd_landing_variance_two (p : State)
    (hs : p.level % 2 = 0) (hD : p.offset % 2 ≠ 0) :
    (fullOddLandingSecond p).toReal - (fullOddLandingMean p).toReal ^ 2 = 2 := by
  obtain ⟨hm, hq⟩ := actual_odd_landing_full_moments p hs hD
  rw [hm, hq]
  norm_num

theorem full_final_down_holding_zero (D : ℤ) (hD : D % 2 ≠ 0) :
    fullPositiveHoldingMean (advance ⟨1, D⟩ true) = 0 ∧
      fullPositiveHoldingSecond (advance ⟨1, D⟩ true) = 0 := by
  simp [advance_odd_true_succ 0 D hD, fullPositiveHoldingMean,
    fullPositiveHoldingSecond]

end
end Collatz.N04EpochClockControl
