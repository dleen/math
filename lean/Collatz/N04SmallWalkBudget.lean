import Collatz.N04DirectionExtraction
import Collatz.N04ExcursionTruncatedBudget
import Collatz.N04DepartureMoments
import Collatz.N04ExcursionTail
import Collatz.N04PhysicalExcursionBudget

/-!
# Actual raw-clock payment at a small direction count

A nonnegative level/holding potential pays one raw step with a charge only
at an actual direction. The direction cap is imposed before observing future
bits. This deliberately uses a loose universal constant; the consumer needs
the square-root scale, rather than the sharper constant in Lemma S.
-/

namespace Collatz.N04SmallWalkBudget

noncomputable section

open Set MeasureTheory Filter
open Collatz.ShortcutPair Collatz.N04ClockMartingale Collatz.N04StoppedFreshTape
open Collatz.N04ExcursionProcess Collatz.N04EpochExtraction
open Collatz.N04StoppedHoldingMoments Collatz.N04DeparturePayloads
open Collatz.N04DirectionExtraction Collatz.N04ExcursionTruncatedBudget
open scoped BigOperators Classical Topology

local instance smallWalkMeasurableState : MeasurableSpace State := ⊤

/-- Integrated level-weight deficit. -/
def deficit (s : ℕ) : ℝ :=
  20 * s - ∑ j ∈ Finset.Icc 1 s, Holding.levelWeight j

theorem deficit_zero : deficit 0 = 0 := by simp [deficit]

theorem deficit_succ (s : ℕ) :
    deficit (s + 1) = deficit s + 20 - Holding.levelWeight (s + 1) := by
  rw [deficit, Finset.sum_Icc_succ_top (by omega : 1 ≤ s + 1)]
  simp only [deficit, Nat.cast_add, Nat.cast_one]
  ring

/-- The existing aggregate valuation bound gives a signed margin. -/
theorem deficit_lower (s : ℕ) : 10 * s ≤ deficit s := by
  by_cases hs : s = 0
  · subst s; simp [deficit_zero]
  have hb := Holding.sum_levelWeight (H := s + 1) (by omega)
  have hsR : (1 : ℝ) ≤ s := by exact_mod_cast Nat.pos_of_ne_zero hs
  simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one] at hb
  unfold deficit
  linarith

/-- Minus the one-sided Poisson corrector, without invoking optional stopping. -/
def levelPayment : ℕ → ℝ
  | 0 => 0
  | s + 1 => levelPayment s + 2 * deficit s

theorem levelPayment_lower (s : ℕ) : 20 * (s : ℝ) - 20 ≤ levelPayment s := by
  induction s with
  | zero => norm_num [levelPayment]
  | succ s ih =>
    cases s with
    | zero => norm_num [levelPayment, deficit_zero]
    | succ s =>
      have hd := deficit_lower (s + 1)
      have hs : (1 : ℝ) ≤ s + 1 := by exact_mod_cast (by omega : 1 ≤ s + 1)
      simp only [levelPayment, Nat.cast_add, Nat.cast_one] at *
      linarith

theorem levelPayment_laplacian (s : ℕ) (hs : 0 < s) :
    (levelPayment (s + 1) + levelPayment (s - 1)) / 2 =
      levelPayment s + 20 - Holding.levelWeight s := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hs)
  rw [show j + 1 - 1 = j by omega, levelPayment, deficit_succ]
  rw [levelPayment]
  ring

def rawPayment (p : State) : ℝ :=
  levelPayment p.level + Holding.holdingPotential p - Holding.levelWeight p.level + 20

/-- Boundary killing discards a nonnegative terminal potential. -/
def payment (p : State) : ℝ := if p.level = 0 then 0 else rawPayment p

theorem rawPayment_nonneg (p : State) : 0 ≤ rawPayment p := by
  by_cases hs : p.level = 0
  · simp only [rawPayment, hs, levelPayment]
    have hh := Holding.holdingPotential_nonneg p
    have hp0 : padicValNat 2 0 = 0 := by decide
    norm_num [Holding.levelWeight, Valuation.levelExponent, hp0] at *
    linarith
  · have hs0 : 0 < p.level := Nat.pos_of_ne_zero hs
    have hl := levelPayment_lower p.level
    have hw := Valuation.levelExponent_le_linear hs0
    have hwR : (Valuation.levelExponent p.level : ℝ) ≤ p.level + 2 := by
      exact_mod_cast hw
    have hh := Holding.holdingPotential_nonneg p
    have hsR : (1 : ℝ) ≤ p.level := by exact_mod_cast hs0
    unfold rawPayment Holding.levelWeight
    linarith

theorem payment_nonneg (p : State) : 0 ≤ payment p := by
  unfold payment
  split_ifs
  · exact le_rfl
  · exact rawPayment_nonneg p

theorem payment_le_rawPayment (p : State) : payment p ≤ rawPayment p := by
  unfold payment
  split_ifs
  · exact rawPayment_nonneg p
  · exact le_rfl

/-- The load-bearing actual-kernel drift: horizontal steps incur no direction
charge. Killing is included in the charged direction. -/
theorem payment_drift (p : State) (hp : 0 < p.level) :
    1 + (payment (advance p false) + payment (advance p true)) / 2 ≤
      payment p + 20 * (directionIndicator p : ℝ) := by
  conv_rhs => rw [payment, ite_eq_right (Nat.ne_of_gt hp)]
  by_cases hd : p.offset % 2 = 0
  · have hf := Holding.advance_level_even hd false
    have ht := Holding.advance_level_even hd true
    have hh := Holding.holdingPotential_even hp hd
    rw [payment, ite_eq_right (by omega : (advance p false).level ≠ 0),
      payment, ite_eq_right (by omega : (advance p true).level ≠ 0)]
    simp only [rawPayment, hf, ht, directionIndicator, hd, ne_eq,
      not_true_eq_false, and_false, ite_false, Nat.cast_zero, mul_zero]
    linarith
  · have hf := Holding.advance_level_odd_false hd
    have ht := Holding.advance_level_odd_true hp hd
    have hh := Holding.holdingPotential_of_odd hp hd
    have hfB := Holding.holdingPotential_le (advance p false)
    have htB := Holding.holdingPotential_le (advance p true)
    have hpf := payment_le_rawPayment (advance p false)
    have hpt := payment_le_rawPayment (advance p true)
    have hl := levelPayment_laplacian p.level hp
    simp only [rawPayment, hf, ht] at hpf hpt
    simp only [hf] at hfB
    simp only [ht] at htB
    simp only [rawPayment, hh, directionIndicator, hp, hd, ne_eq,
      not_false_eq_true, and_self, ite_true, Nat.cast_one, mul_one]
    linarith

theorem payment_level_one (D : ℤ) : payment ⟨1, D⟩ ≤ 20 := by
  have hh := Holding.holdingPotential_le (⟨1, D⟩ : State)
  simp only [payment, rawPayment, Nat.one_ne_zero, ite_false, levelPayment,
    deficit_zero, mul_zero, zero_add]
  linarith

/-- Exact expected number of directions paid up to the direction cap. -/
def walkBudget (L s : ℕ) : ℝ := ∑ n ∈ Finset.range L, walkSurvival n s

theorem walkBudget_nonneg (L s : ℕ) : 0 ≤ walkBudget L s :=
  Finset.sum_nonneg (fun n _ => (walkSurvival_bounds n s).1)

theorem walkBudget_zero_level (L : ℕ) : walkBudget L 0 = 0 := by
  simp [walkBudget, walkSurvival_zero]

theorem walkBudget_succ (L s : ℕ) :
    walkBudget (L + 1) s = walkBudget L s + walkSurvival L s := by
  exact Finset.sum_range_succ _ _

theorem walkBudget_succ_le (L s : ℕ) : walkBudget (L + 1) s ≤ walkBudget L s + 1 := by
  rw [walkBudget_succ]
  linarith [(walkSurvival_bounds L s).2]

theorem walkBudget_direction (L s : ℕ) :
    walkBudget (L + 1) (s + 1) =
      1 + (walkBudget L (s + 2) + walkBudget L s) / 2 := by
  induction L with
  | zero => simp [walkBudget, walkSurvival, Binary.survival]
  | succ L ih =>
    rw [walkBudget_succ, walkBudget_succ L (s + 2), walkBudget_succ L s,
      walkSurvival_succ, ih]
    ring

/-- Holding only delays directions, so the finite direction budget is paid
by the existing finite actual raw-clock budget at the same horizon. -/
theorem walkBudget_le_raw_cost (L : ℕ) (p : State) :
    walkBudget L p.level ≤ Binary.cost advance N04ExcursionUniformCost.ZeroLevel
      (fun _ => 1) L p := by
  induction L generalizing p with
  | zero => simp [walkBudget, Binary.cost]
  | succ L ih =>
    by_cases hp : p.level = 0
    · simp [walkBudget_zero_level, Binary.cost, N04ExcursionUniformCost.ZeroLevel, hp]
    · have hp0 : 0 < p.level := Nat.pos_of_ne_zero hp
      have h0 := ih (advance p false)
      have h1 := ih (advance p true)
      simp only [Binary.cost, N04ExcursionUniformCost.ZeroLevel, hp, ite_false, Binary.avg]
      by_cases hd : p.offset % 2 = 0
      · rw [Holding.advance_level_even hd false] at h0
        rw [Holding.advance_level_even hd true] at h1
        have h := walkBudget_succ_le L p.level
        linarith
      · obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero hp
        rw [Holding.advance_level_odd_false hd, hs] at h0
        rw [Holding.advance_level_odd_true hp0 hd, hs] at h1
        rw [hs, walkBudget_direction]
        change walkBudget L (s + 2) ≤ _ at h0
        change walkBudget L s ≤ _ at h1
        linarith

theorem walkBudget_sqrt (L : ℕ) (hL : 0 < L) :
    walkBudget L 1 ≤ 42 * Real.sqrt (2 * (L : ℝ)) :=
  (walkBudget_le_raw_cost L ⟨1, 1⟩).trans
    (finite_positive_cost_bound L hL 1)

/-- Raw-horizon approximation, stopped before the next direction after
the budget has been used. Every holding before that cap is retained. -/
def cappedClock : ℕ → ℕ → State → Tape → ℝ
  | 0, _, _, _ => 0
  | N + 1, L, p, W => if p.level = 0 ∨ L = 0 then 0 else
      1 + cappedClock N (L - directionIndicator p) (excursionStep p (W 0)) (shift 1 W)

theorem cappedClock_bounds (N L : ℕ) (p : State) (W : Tape) :
    0 ≤ cappedClock N L p W ∧ cappedClock N L p W ≤ N := by
  induction N generalizing L p W with
  | zero => simp [cappedClock]
  | succ N ih =>
    rw [cappedClock]
    split_ifs
    · constructor <;> positivity
    · have hi := ih (L - directionIndicator p) (excursionStep p (W 0)) (shift 1 W)
      push_cast
      constructor <;> linarith

theorem measurable_cappedClock (N L : ℕ) (p : State) : Measurable (cappedClock N L p) := by
  induction N generalizing L p with
  | zero => exact measurable_const
  | succ N ih =>
    by_cases hp : p.level = 0 ∨ L = 0
    · simp only [cappedClock, hp, ite_true]
      exact measurable_const
    · have heq : cappedClock (N + 1) L p = fun W => 1 + if W 0 = true then
          cappedClock N (L - directionIndicator p) (excursionStep p true) (shift 1 W)
        else cappedClock N (L - directionIndicator p) (excursionStep p false) (shift 1 W) := by
        funext W
        cases hb : W 0 <;> simp [cappedClock, hp, hb]
      rw [heq]
      exact measurable_const.add (Measurable.ite (measurableSet_bitEvent true)
        ((ih _ _).comp (measurable_shift 1)) ((ih _ _).comp (measurable_shift 1)))

theorem integrable_cappedClock (N L : ℕ) (p : State) :
    Integrable (cappedClock N L p) clockTapeLaw := by
  apply Integrable.of_bound (measurable_cappedClock N L p).aestronglyMeasurable (N : ℝ)
  exact ae_of_all _ (fun W => by
    rw [Real.norm_eq_abs, abs_of_nonneg (cappedClock_bounds N L p W).1]
    exact (cappedClock_bounds N L p W).2)

theorem integral_cappedClock_le (N L : ℕ) (p : State) :
    (∫ W, cappedClock N L p W ∂clockTapeLaw) ≤ payment p + 20 * walkBudget L p.level := by
  induction N generalizing L p with
  | zero =>
    simp only [cappedClock, integral_zero]
    exact add_nonneg (payment_nonneg p)
      (mul_nonneg (by norm_num) (walkBudget_nonneg L p.level))
  | succ N ih =>
    by_cases hp : p.level = 0 ∨ L = 0
    · simp only [cappedClock, hp, ite_true, integral_zero]
      exact add_nonneg (payment_nonneg p)
        (mul_nonneg (by norm_num) (walkBudget_nonneg L p.level))
    · have hp0 : 0 < p.level := by omega
      have hL : 0 < L := by omega
      have heq : cappedClock (N + 1) L p = fun W => 1 +
          cappedClock N (L - directionIndicator p) (excursionStep p (W 0)) (shift 1 W) := by
        funext W
        simp [cappedClock, hp]
      have hi : Integrable (fun W =>
          cappedClock N (L - directionIndicator p) (excursionStep p (W 0)) (shift 1 W))
          clockTapeLaw := by
        have h := (integrable_cappedClock (N + 1) L p).sub (integrable_const (1 : ℝ))
        convert h using 1
        funext W
        rw [heq]
        simp
      rw [heq, integral_add (integrable_const (1 : ℝ)) hi]
      rw [integral_branch_future _ (fun b => measurable_cappedClock N _ _)
        (fun b => integrable_cappedClock N _ _)]
      simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
        one_smul, excursionStep, Nat.ne_of_gt hp0, ite_false]
      have h0 := ih (L - directionIndicator p) (advance p false)
      have h1 := ih (L - directionIndicator p) (advance p true)
      have hd := payment_drift p hp0
      by_cases he : p.offset % 2 = 0
      · have hdir : directionIndicator p = 0 := by simp [directionIndicator, he]
        rw [hdir, Nat.sub_zero, Holding.advance_level_even he false] at h0
        rw [hdir, Nat.sub_zero, Holding.advance_level_even he true] at h1
        rw [hdir] at hd
        simp only [hdir, Nat.sub_zero]
        norm_num only [Nat.cast_zero, mul_zero, add_zero] at hd
        linarith
      · have hdir : directionIndicator p = 1 := by simp [directionIndicator, hp0, he]
        obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hp0)
        obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hL)
        rw [hdir, Nat.succ_sub_one, Holding.advance_level_odd_false he, hs] at h0
        rw [hdir, Nat.succ_sub_one, Holding.advance_level_odd_true hp0 he, hs] at h1
        change (∫ W, cappedClock N l (advance p false) W ∂clockTapeLaw) ≤
          payment (advance p false) + 20 * walkBudget l (s + 2) at h0
        change (∫ W, cappedClock N l (advance p true) W ∂clockTapeLaw) ≤
          payment (advance p true) + 20 * walkBudget l s at h1
        simp only [hdir, Nat.succ_sub_one]
        rw [hs, walkBudget_direction]
        rw [hdir] at hd
        norm_num only [Nat.cast_one, mul_one] at hd
        linarith

theorem directionCount_mono (p : State) (W : Tape) :
    Monotone (fun N => directionCount N p W) := by
  apply monotone_nat_of_le_succ
  intro N
  rw [directionCount_succ_end]
  omega

/-- Before a cap larger than the complete direction count, every literal
positive raw step is retained. -/
theorem cappedClock_eq_positiveClock (N L : ℕ) (p : State) (W : Tape)
    (hcount : directionCount N p W < L) :
    cappedClock N L p W = pathCount positiveTimeReward N p W := by
  induction N generalizing L p W with
  | zero => simp [cappedClock, pathCount]
  | succ N ih =>
    by_cases hp : p.level = 0
    · have hb := pathCount_boundary (reward := positiveTimeReward)
        (fun q hq => by simp [positiveTimeReward, hq]) (N + 1) p hp W
      simp [cappedClock, hp, hb]
    · have hL : L ≠ 0 := by omega
      have ht : directionCount N (excursionStep p (W 0)) (shift 1 W) <
          L - directionIndicator p := by
        rw [directionCount] at hcount
        omega
      simp only [cappedClock, hp, hL, or_self, ite_false, pathCount,
        positiveTimeReward, ih _ _ _ ht]

theorem directionCount_le_K (x : OddOffset) (W : Tape) (h : returns x W) (N : ℕ) :
    directionCount N (start x W) (shift 1 W) ≤ K x W := by
  let r := firstReturn (x, W) - 1
  change directionCount N (start x W) (shift 1 W) ≤
    directionCount r (start x W) (shift 1 W)
  by_cases hN : N ≤ r
  · exact directionCount_mono _ _ hN
  · have heq : N = r + (N - r) := by omega
    rw [heq, directionCount_stable _ _ _ _ (at_firstReturn_zero x W h)]

def departedCappedClock (N L : ℕ) (x : OddOffset) (W : Tape) : ℝ :=
  cappedClock N L (start x W) (shift 1 W)

theorem departedCappedClock_bounds (N L : ℕ) (x : OddOffset) (W : Tape) :
    0 ≤ departedCappedClock N L x W ∧ departedCappedClock N L x W ≤ N :=
  cappedClock_bounds N L _ _

theorem measurable_departedCappedClock (N L : ℕ) (x : OddOffset) :
    Measurable (departedCappedClock N L x) := by
  have heq : departedCappedClock N L x = fun W => if W 0 = true then
      cappedClock N L (advance ⟨0, (x : ℤ)⟩ true) (shift 1 W)
    else cappedClock N L (advance ⟨0, (x : ℤ)⟩ false) (shift 1 W) := by
    funext W
    cases hb : W 0 <;> simp [departedCappedClock, start, hb]
  rw [heq]
  exact Measurable.ite (measurableSet_bitEvent true)
    ((measurable_cappedClock N L _).comp (measurable_shift 1))
    ((measurable_cappedClock N L _).comp (measurable_shift 1))

theorem integrable_departedCappedClock (N L : ℕ) (x : OddOffset) :
    Integrable (departedCappedClock N L x) clockTapeLaw := by
  apply Integrable.of_bound (measurable_departedCappedClock N L x).aestronglyMeasurable (N : ℝ)
  exact ae_of_all _ (fun W => by
    rw [Real.norm_eq_abs, abs_of_nonneg (departedCappedClock_bounds N L x W).1]
    exact (departedCappedClock_bounds N L x W).2)

theorem integral_departedCappedClock_le (N L : ℕ) (x : OddOffset) :
    (∫ W, departedCappedClock N L x W ∂clockTapeLaw) ≤ 20 + 20 * walkBudget L 1 := by
  unfold departedCappedClock start
  rw [integral_branch_future _ (fun b => measurable_cappedClock N L _)
    (fun b => integrable_cappedClock N L _)]
  have h0 := integral_cappedClock_le N L (advance ⟨0, (x : ℤ)⟩ false)
  have h1 := integral_cappedClock_le N L (advance ⟨0, (x : ℤ)⟩ true)
  have hl (b : Bool) : (advance ⟨0, (x : ℤ)⟩ b).level = 1 := by
    cases b <;> simp [advance, x.property]
  have hp (b : Bool) : payment (advance ⟨0, (x : ℤ)⟩ b) ≤ 20 := by
    have hlev := hl b
    have heq : advance ⟨0, (x : ℤ)⟩ b =
        ⟨1, (advance ⟨0, (x : ℤ)⟩ b).offset⟩ := by
      cases he : advance ⟨0, (x : ℤ)⟩ b
      simp only [he] at hlev
      simp [hlev]
    rw [heq]
    exact payment_level_one _
  rw [hl false] at h0
  rw [hl true] at h1
  linarith [hp false, hp true]

def finiteSmallClock (N : ℕ) (L : ℝ) (x : OddOffset) (W : Tape) : ℝ :=
  if (K x W : ℝ) ≤ L then min (excursionLength x W) (N + 1) else 0

theorem finiteSmallClock_bounds (N : ℕ) (L : ℝ) (x : OddOffset) (W : Tape) :
    0 ≤ finiteSmallClock N L x W ∧ finiteSmallClock N L x W ≤ N + 1 := by
  unfold finiteSmallClock
  split_ifs
  · exact ⟨le_min (excursionLength_nonneg x W) (by positivity), min_le_right _ _⟩
  · constructor <;> positivity

set_option maxHeartbeats 1000000 in
theorem measurable_finiteSmallClock (N : ℕ) (L : ℝ) (x : OddOffset) :
    Measurable (finiteSmallClock N L x) := by
  have hmK : Measurable (fun W => (K x W : ℝ)) :=
    (measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_K x)
  have hmR : Measurable (excursionLength x) :=
    measurable_excursionLength.comp (measurable_const.prodMk measurable_id)
  exact Measurable.ite (measurableSet_le hmK measurable_const)
    (hmR.min measurable_const) measurable_const

theorem integrable_finiteSmallClock (N : ℕ) (L : ℝ) (x : OddOffset) :
    Integrable (finiteSmallClock N L x) clockTapeLaw := by
  apply Integrable.of_bound (measurable_finiteSmallClock N L x).aestronglyMeasurable
    ((N : ℝ) + 1)
  exact ae_of_all _ (fun W => by
    rw [Real.norm_eq_abs, abs_of_nonneg (finiteSmallClock_bounds N L x W).1]
    exact (finiteSmallClock_bounds N L x W).2)

/-- This domination is proved using the complete count only after the capped
clock has been defined predictably. No future count enters a holding mean. -/
theorem finiteSmallClock_le_capped (N : ℕ) {L : ℝ} (hL : 0 ≤ L)
    (x : OddOffset) (W : Tape) (hret : returns x W) :
    finiteSmallClock N L x W ≤ 1 + departedCappedClock N (Nat.floor L + 1) x W := by
  by_cases hsmall : (K x W : ℝ) ≤ L
  · have hKn : K x W ≤ Nat.floor L := (Nat.le_floor_iff hL).2 hsmall
    have hcap : directionCount N (start x W) (shift 1 W) < Nat.floor L + 1 :=
      lt_of_le_of_lt (directionCount_le_K x W hret N) (by omega)
    rw [departedCappedClock, cappedClock_eq_positiveClock N _ _ _ hcap]
    let r := firstReturn (x, W) - 1
    have hzero := at_firstReturn_zero x W hret
    have hpos : ∀ k < r, 0 < (excursionState k (start x W) (shift 1 W)).level := by
      intro k hk
      rw [excursionState_before_firstReturn x W k (by dsimp [r] at hk; omega)]
      exact firstReturn_intermediate_positive x W (by omega) (by dsimp [r] at hk; omega)
    rw [N04PhysicalExcursionBudget.positive_clock_eq_min N r _ _ hzero hpos]
    have hr := firstReturn_ge_two x W hret
    have hradd : (r : ℝ) + 1 = excursionLength x W := by
      unfold excursionLength
      exact_mod_cast (show r + 1 = firstReturn (x, W) by dsimp [r]; omega)
    simp only [finiteSmallClock, hsmall, ite_true]
    rw [← hradd]
    by_cases hN : N ≤ r
    · rw [Nat.min_eq_left hN, min_eq_right (by exact_mod_cast Nat.add_le_add_right hN 1)]
      linarith
    · rw [Nat.min_eq_right (by omega : r ≤ N),
        min_eq_left (by exact_mod_cast Nat.add_le_add_right (show r ≤ N by omega) 1)]
      linarith
  · simp only [finiteSmallClock, hsmall, ite_false]
    have h := (departedCappedClock_bounds N (Nat.floor L + 1) x W).1
    linarith

theorem finiteSmallClock_eventually (L : ℝ) (x : OddOffset) (W : Tape) :
    ∀ᶠ N : ℕ in atTop, finiteSmallClock N L x W =
      N04ExcursionTail.smallClock (fun W => (K x W : ℝ)) (excursionLength x) L W := by
  filter_upwards [eventually_ge_atTop (firstReturn (x, W))] with N hN
  have hR : excursionLength x W ≤ (N : ℝ) + 1 := by
    unfold excursionLength
    have h : (firstReturn (x, W) : ℝ) ≤ N := by exact_mod_cast hN
    linarith
  simp only [finiteSmallClock, N04ExcursionTail.smallClock, min_eq_left hR]

set_option maxHeartbeats 1000000 in
/-- Integrability and the physical reward bound follow from finite raw-clock
approximations. Neither is supplied as a source premise. -/
theorem actual_smallClock_budget {L : ℝ} (hL : 0 ≤ L) (x : OddOffset) :
    Integrable (N04ExcursionTail.smallClock (fun W => (K x W : ℝ))
      (excursionLength x) L) clockTapeLaw ∧
    (∫ W, N04ExcursionTail.smallClock (fun W => (K x W : ℝ))
      (excursionLength x) L W ∂clockTapeLaw) ≤ 21 + 20 * walkBudget (Nat.floor L + 1) 1 := by
  apply N04DepartureMoments.integrable_of_eventually_constant_bounds
    (finiteSmallClock · L x) _ (21 + 20 * walkBudget (Nat.floor L + 1) 1)
  · have h := walkBudget_nonneg (Nat.floor L + 1) 1
    linarith
  · exact fun N => measurable_finiteSmallClock N L x
  · exact fun N => integrable_finiteSmallClock N L x
  · exact fun N W => (finiteSmallClock_bounds N L x W).1
  · exact Measurable.ite (measurableSet_le
      ((measurable_of_countable (fun n : ℕ => (n : ℝ))).comp (measurable_K x))
      measurable_const) (measurable_excursionLength.comp
      (measurable_const.prodMk measurable_id)) measurable_const
  · intro W
    unfold N04ExcursionTail.smallClock
    split_ifs
    · exact excursionLength_nonneg x W
    · exact le_rfl
  · intro N
    have hi := (integrable_const (1 : ℝ)).add
      (integrable_departedCappedClock N (Nat.floor L + 1) x)
    have h := integral_mono_ae (integrable_finiteSmallClock N L x) hi (by
      filter_upwards [returns_ae x] with W hW
      exact finiteSmallClock_le_capped N hL x W hW)
    simp only [Pi.add_apply] at h
    rw [integral_add (integrable_const (1 : ℝ))
      (integrable_departedCappedClock N (Nat.floor L + 1) x)] at h
    simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one,
      one_smul] at h
    linarith [integral_departedCappedClock_le N (Nat.floor L + 1) x]
  · exact ae_of_all _ (fun W => finiteSmallClock_eventually L x W)

/-- Uniform signed-offset square-root small-walk physical moment, the exact
consumer observable required by `N04ExcursionTail.small_clock_scaled`. -/
theorem actual_smallClock_moment {L : ℝ} (hL : 1 ≤ L) (x : OddOffset) :
    Integrable (N04ExcursionTail.smallClock (fun W => (K x W : ℝ))
      (excursionLength x) L) clockTapeLaw ∧
    (∫ W, N04ExcursionTail.smallClock (fun W => (K x W : ℝ))
      (excursionLength x) L W ∂clockTapeLaw) ≤ 1701 * Real.sqrt L := by
  obtain ⟨hi, hb⟩ := actual_smallClock_budget (by linarith : 0 ≤ L) x
  refine ⟨hi, hb.trans ?_⟩
  have hw := walkBudget_sqrt (Nat.floor L + 1) (by omega)
  have hfloor : (Nat.floor L : ℝ) ≤ L := Nat.floor_le (by linarith)
  have hs : Real.sqrt (2 * ((Nat.floor L + 1 : ℕ) : ℝ)) ≤ 2 * Real.sqrt L := by
    have h := Real.sqrt_le_sqrt (show 2 * ((Nat.floor L + 1 : ℕ) : ℝ) ≤ 4 * L by
      push_cast
      linarith)
    have heq : Real.sqrt (4 * L) = 2 * Real.sqrt L := by
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
      norm_num
    exact h.trans_eq heq
  have hs1 : 1 ≤ Real.sqrt L := by simpa using Real.sqrt_le_sqrt hL
  linarith

/-- Direct moving-cutoff supplier. The same constant works for every signed
odd departure, and its small-cutoff payment tends to zero with `η`. -/
theorem actual_smallClock_scaled (x : OddOffset) {t η : ℝ}
    (ht : 0 < t) (hη : 0 ≤ η) (hcut : 1 ≤ η * t) :
    Real.sqrt t * clockTapeLaw.real
      {W | t < excursionLength x W ∧ (K x W : ℝ) ≤ η * t} ≤
      1701 * Real.sqrt η := by
  obtain ⟨hi, hm⟩ := actual_smallClock_moment hcut x
  exact N04ExcursionTail.small_clock_scaled clockTapeLaw
    (fun W => (K x W : ℝ)) (excursionLength x)
    (excursionLength_nonneg x) ht hη hi hm

end
end Collatz.N04SmallWalkBudget
