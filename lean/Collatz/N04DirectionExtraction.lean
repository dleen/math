import Collatz.N04DeparturePayloads
import Collatz.N04WalkReflection
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Actual positive-level direction count

The count reads the literal odd-offset pre-step states of the first-return
excursion. Departure is excluded and the killing direction is included.
Finite survival rewards are harmonic through horizontal holdings; no law of an
independently supplied direction tape is assumed.
-/

namespace Collatz.N04DirectionExtraction

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter Function
open Collatz.ShortcutPair Collatz.N04ClockMartingale Collatz.N04StoppedFreshTape
open Collatz.N04ExcursionProcess Collatz.N04EpochExtraction
open Collatz.N04StoppedHoldingMoments Collatz.N04DeparturePayloads
open scoped BigOperators ENNReal Topology Classical

local instance directionMeasurableState : MeasurableSpace State := ⊤

/-- The direction is chosen only at a positive-level odd-offset state. -/
def directionIndicator (p : State) : ℕ :=
  if 0 < p.level ∧ p.offset % 2 ≠ 0 then 1 else 0

/-- Number of actual directions among the first `H` frozen-excursion steps. -/
def directionCount : ℕ → State → Tape → ℕ
  | 0, _, _ => 0
  | H + 1, p, Z => directionIndicator p +
      directionCount H (excursionStep p (Z 0)) (shift 1 Z)

theorem directionCount_sum (H : ℕ) (p : State) (Z : Tape) :
    directionCount H p Z =
      ∑ r ∈ Finset.range H, directionIndicator (excursionState r p Z) := by
  induction H generalizing p Z with
  | zero => simp [directionCount]
  | succ H ih =>
      rw [directionCount, ih, Finset.sum_range_succ']
      rw [add_comm]
      rfl

theorem directionCount_succ_end (H : ℕ) (p : State) (Z : Tape) :
    directionCount (H + 1) p Z = directionCount H p Z +
      directionIndicator (excursionState H p Z) := by
  simp only [directionCount_sum, Finset.sum_range_succ]

theorem directionCount_boundary (H : ℕ) (p : State) (Z : Tape)
    (hp : p.level = 0) : directionCount H p Z = 0 := by
  induction H generalizing Z with
  | zero => rfl
  | succ H ih => simp [directionCount, directionIndicator, excursionStep, hp, ih]

theorem directionCount_add (H J : ℕ) (p : State) (Z : Tape) :
    directionCount (H + J) p Z = directionCount H p Z +
      directionCount J (excursionState H p Z) (shift H Z) := by
  induction J with
  | zero => simp [directionCount]
  | succ J ih =>
      rw [Nat.add_succ, directionCount_succ_end, ih,
        directionCount_succ_end, excursionState_add]
      omega

theorem directionCount_stable (H J : ℕ) (p : State) (Z : Tape)
    (hH : (excursionState H p Z).level = 0) :
    directionCount (H + J) p Z = directionCount H p Z := by
  rw [directionCount_add, directionCount_boundary _ _ _ hH, Nat.add_zero]

theorem directionIndicator_le_one (p : State) : directionIndicator p ≤ 1 := by
  unfold directionIndicator
  split_ifs <;> omega

theorem directionCount_le (H : ℕ) (p : State) (Z : Tape) : directionCount H p Z ≤ H := by
  induction H generalizing p Z with
  | zero => exact le_rfl
  | succ H ih =>
      rw [directionCount]
      have := ih (excursionStep p (Z 0)) (shift 1 Z)
      have := directionIndicator_le_one p
      omega

theorem measurable_directionCount (H : ℕ) (p : State) :
    Measurable (directionCount H p) := by
  change Measurable (fun Z => directionCount H p Z)
  simp_rw [directionCount_sum]
  exact Finset.measurable_sum _ (fun r _ =>
    (measurable_from_top (f := directionIndicator)).comp (measurable_excursionState r p))

/-- Every direction flips the level parity; horizontal steps preserve it. -/
theorem level_direction_parity (H : ℕ) (p : State) (Z : Tape) :
    ((excursionState H p Z).level + directionCount H p Z) % 2 = p.level % 2 := by
  induction H generalizing p Z with
  | zero => simp [directionCount]
  | succ H ih =>
      simp only [excursionState, directionCount]
      have hi := ih (excursionStep p (Z 0)) (shift 1 Z)
      by_cases hp : p.level = 0
      · simpa [excursionStep, directionIndicator, hp] using hi
      · by_cases hd : p.offset % 2 = 0
        · have hl : (excursionStep p (Z 0)).level = p.level := by
            cases Z 0 <;> simp [excursionStep, advance, hp, hd]
          simp only [directionIndicator, hd, ne_eq, not_true_eq_false, and_false,
            ite_false, zero_add]
          simpa only [hl] using hi
        · have hdI : directionIndicator p = 1 := by simp [directionIndicator, hp, hd]
          rw [hdI]
          cases p with
          | mk s D =>
              cases s with
              | zero => exact (hp rfl).elim
              | succ s =>
                  cases hb : Z 0 <;>
                    simp [excursionStep, advance, hd, hb] at hi ⊢ <;> omega

theorem zero_directionCount_level (H : ℕ) (p : State) (Z : Tape)
    (hcount : directionCount H p Z = 0) : (excursionState H p Z).level = p.level := by
  induction H generalizing p Z with
  | zero => rfl
  | succ H ih =>
      have hpI : directionIndicator p = 0 := by
        rw [directionCount] at hcount
        omega
      have htail : directionCount H (excursionStep p (Z 0)) (shift 1 Z) = 0 := by
        rw [directionCount] at hcount
        omega
      rw [excursionState, ih _ _ htail]
      by_cases hp : p.level = 0
      · simp [excursionStep, hp]
      · have hd : p.offset % 2 = 0 := by
          by_contra hd
          simp [directionIndicator, hp, hd] at hpI
        cases Z 0 <;> simp [excursionStep, advance, hp, hd]

/-- Literal departure state; both departure bits start at level one. -/
def start (x : OddOffset) (W : Tape) : State := advance ⟨0, (x : ℤ)⟩ (W 0)

theorem start_level (x : OddOffset) (W : Tape) : (start x W).level = 1 := by
  cases hb : W 0 <;> simp [start, advance, x.property, hb]

/-- Number of positive odd-offset directions before first raw return.
On the exceptional nonreturn set the existing zero-valued first-return
totalization gives zero. -/
def K (x : OddOffset) (W : Tape) : ℕ :=
  directionCount (firstReturn (x, W) - 1) (start x W) (shift 1 W)

theorem excursionState_before_firstReturn (x : OddOffset) (W : Tape)
    (H : ℕ) (hH : H + 1 ≤ firstReturn (x, W)) :
    excursionState H (start x W) (shift 1 W) = rawFutureState x (H + 1) W := by
  induction H with
  | zero => rfl
  | succ H ih =>
      rw [excursionState_succ_end, ih (by omega)]
      have hpos := firstReturn_intermediate_positive x W
        (show 0 < H + 1 by omega) (show H + 1 < firstReturn (x, W) by omega)
      rw [excursionStep, ite_eq_right (Nat.ne_of_gt hpos)]
      simpa only [rawFutureState, shift, Nat.add_comm 1 H] using
        (driverRun_succ_end advance (H + 1) (⟨0, (x : ℤ)⟩ : State) W).symm

theorem at_firstReturn_zero (x : OddOffset) (W : Tape) (h : returns x W) :
    (excursionState (firstReturn (x, W) - 1) (start x W) (shift 1 W)).level = 0 := by
  have hr := firstReturn_spec x W h
  rw [excursionState_before_firstReturn x W _ (by omega),
    show firstReturn (x, W) - 1 + 1 = firstReturn (x, W) by omega]
  exact hr.2

/-- The frozen definition counts exactly pre-step raw states at times
`1,...,firstReturn-1`; departure and every coast are excluded. -/
theorem K_raw_sum (x : OddOffset) (W : Tape) :
    K x W = ∑ r ∈ Finset.range (firstReturn (x, W) - 1),
      directionIndicator (rawFutureState x (r + 1) W) := by
  rw [K, directionCount_sum]
  apply Finset.sum_congr rfl
  intro r hr
  rw [excursionState_before_firstReturn x W r (by
    have := Finset.mem_range.mp hr
    omega)]

theorem K_odd (x : OddOffset) (W : Tape) (h : returns x W) : K x W % 2 = 1 := by
  have hp := level_direction_parity (firstReturn (x, W) - 1) (start x W) (shift 1 W)
  rw [at_firstReturn_zero x W h, start_level, Nat.zero_add] at hp
  exact hp

theorem K_le_firstReturn (x : OddOffset) (W : Tape) : K x W ≤ firstReturn (x, W) - 1 :=
  directionCount_le _ _ _

theorem measurable_K (x : OddOffset) : Measurable (K x) := by
  have hr : Measurable (fun W : Tape => firstReturn (x, W) - 1) :=
    (measurable_of_countable (fun r : ℕ => r - 1)).comp
      (measurable_firstReturn.comp (measurable_const.prodMk measurable_id))
  have hm (H : ℕ) : Measurable (fun W : Tape =>
      directionCount H (start x W) (shift 1 W)) := by
    have heq : (fun W : Tape => directionCount H (start x W) (shift 1 W)) =
        fun W => if W 0 = true then
          directionCount H (advance ⟨0, (x : ℤ)⟩ true) (shift 1 W)
        else directionCount H (advance ⟨0, (x : ℤ)⟩ false) (shift 1 W) := by
      funext W
      cases hb : W 0 <;> simp [start, hb]
    rw [heq]
    exact Measurable.ite (measurableSet_bitEvent true)
      ((measurable_directionCount H _).comp (measurable_shift 1))
      ((measurable_directionCount H _).comp (measurable_shift 1))
  have hprod : Measurable (fun p : Tape × ℕ =>
      directionCount p.2 (start x p.1) (shift 1 p.1)) :=
    measurable_from_prod_countable_left hm
  exact hprod.comp (measurable_id.prodMk hr)

/-- Reflection bit convention: false is down, true is up. -/
def walkStep (s : ℕ) (b : Bool) : ℕ :=
  if s = 0 then 0 else if b then s + 1 else s - 1

def walkSurvival (n s : ℕ) : ℝ := Binary.survival walkStep (fun s => s = 0) n s

theorem walkSurvival_zero (n : ℕ) : walkSurvival n 0 = 0 := by
  cases n <;> simp [walkSurvival, Binary.survival]

theorem walkSurvival_bounds (n s : ℕ) :
    0 ≤ walkSurvival n s ∧ walkSurvival n s ≤ 1 :=
  Binary.survival_nonneg_le_one _ _ _ _

theorem walkSurvival_succ (n s : ℕ) :
    walkSurvival (n + 1) (s + 1) =
      (walkSurvival n (s + 2) + walkSurvival n s) / 2 := by
  simp [walkSurvival, Binary.survival, Binary.avg, walkStep, add_comm, add_left_comm]

/-- Raw-horizon approximation to the surviving `n`-direction reward.
At raw cap zero it uses the finite walk's remaining harmonic reward. -/
def finiteReward : ℕ → ℕ → State → Tape → ℝ
  | 0, n, p, _ => walkSurvival n p.level
  | H + 1, n, p, Z =>
      if p.level = 0 ∨ n = 0 then walkSurvival n p.level
      else finiteReward H (n - directionIndicator p)
        (excursionStep p (Z 0)) (shift 1 Z)

theorem finiteReward_boundary (H n : ℕ) (p : State) (Z : Tape) (hp : p.level = 0) :
    finiteReward H n p Z = 0 := by
  cases H <;> simp [finiteReward, hp, walkSurvival_zero]

theorem finiteReward_zero_directions (H : ℕ) (p : State) (Z : Tape) :
    finiteReward H 0 p Z = if p.level = 0 then 0 else 1 := by
  cases H <;> simp [finiteReward, walkSurvival, Binary.survival]

theorem finiteReward_bounds (H n : ℕ) (p : State) (Z : Tape) :
    0 ≤ finiteReward H n p Z ∧ finiteReward H n p Z ≤ 1 := by
  induction H generalizing n p Z with
  | zero => exact walkSurvival_bounds n p.level
  | succ H ih =>
      rw [finiteReward]
      split_ifs
      · exact walkSurvival_bounds _ _
      · exact ih _ _ _

theorem measurable_finiteReward (H n : ℕ) (p : State) :
    Measurable (finiteReward H n p) := by
  induction H generalizing n p with
  | zero => exact measurable_const
  | succ H ih =>
      by_cases hp : p.level = 0 ∨ n = 0
      · simp only [finiteReward, hp, ite_true]
        exact measurable_const
      · have heq : finiteReward (H + 1) n p = fun Z => if Z 0 = true then
            finiteReward H (n - directionIndicator p) (excursionStep p true) (shift 1 Z)
          else finiteReward H (n - directionIndicator p) (excursionStep p false) (shift 1 Z) := by
          funext Z
          cases hb : Z 0 <;> simp [finiteReward, hp, hb]
        rw [heq]
        exact Measurable.ite (measurableSet_bitEvent true)
          ((ih _ _).comp (measurable_shift 1)) ((ih _ _).comp (measurable_shift 1))

theorem integrable_finiteReward (H n : ℕ) (p : State) :
    Integrable (finiteReward H n p) clockTapeLaw := by
  apply Integrable.of_bound (measurable_finiteReward H n p).aestronglyMeasurable 1
  exact Eventually.of_forall (fun Z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (finiteReward_bounds H n p Z).1]
    exact (finiteReward_bounds H n p Z).2)

/-- The remaining-direction harmonic reward is preserved by a literal
canonical raw step. This is the actual fair-direction law across holdings. -/
theorem raw_harmonic (n : ℕ) (p : State) (hp : p.level ≠ 0) (hn : n ≠ 0) :
    (walkSurvival (n - directionIndicator p) (excursionStep p false).level +
      walkSurvival (n - directionIndicator p) (excursionStep p true).level) / 2 =
        walkSurvival n p.level := by
  by_cases hd : p.offset % 2 = 0
  · have hI : directionIndicator p = 0 := by simp [directionIndicator, hd]
    simp [hI, excursionStep, advance, hp, hd]
  · have hI : directionIndicator p = 1 := by simp [directionIndicator, hp, hd]
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn
    cases p with
    | mk s D =>
        cases s with
        | zero => exact (hp rfl).elim
        | succ s =>
            simpa [hI, excursionStep, advance, hd] using (walkSurvival_succ m s).symm

theorem finiteReward_at_return (H n : ℕ) (p : State) (Z : Tape)
    (hH : (excursionState H p Z).level = 0) :
    finiteReward H n p Z = if n < directionCount H p Z then 1 else 0 := by
  induction H generalizing n p Z with
  | zero =>
      change p.level = 0 at hH
      simp [finiteReward, directionCount, hH, walkSurvival_zero]
  | succ H ih =>
      by_cases hp : p.level = 0
      · simp [finiteReward_boundary _ _ _ _ hp, directionCount_boundary _ _ _ hp]
      · cases n with
        | zero =>
            have hcount : 0 < directionCount (H + 1) p Z := by
              by_contra hc
              have hz := zero_directionCount_level (H + 1) p Z (by omega)
              exact hp (hz.symm.trans hH)
            simp [finiteReward_zero_directions, hp, hcount]
        | succ n =>
            have htail : (excursionState H (excursionStep p (Z 0)) (shift 1 Z)).level = 0 := hH
            rw [finiteReward, ite_eq_right (by simp [hp]), ih _ _ _ htail, directionCount]
            have hI := directionIndicator_le_one p
            have hiff : n + 1 - directionIndicator p <
                directionCount H (excursionStep p (Z 0)) (shift 1 Z) ↔
                n + 1 < directionIndicator p +
                  directionCount H (excursionStep p (Z 0)) (shift 1 Z) := by omega
            simp only [hiff]

theorem integral_branch_future (F : Bool → Tape → ℝ)
    (hFm : ∀ b, Measurable (F b)) (hFi : ∀ b, Integrable (F b) clockTapeLaw) :
    (∫ Z, F (Z 0) (shift 1 Z) ∂clockTapeLaw) =
      ((∫ Z, F false Z ∂clockTapeLaw) + (∫ Z, F true Z ∂clockTapeLaw)) / 2 := by
  have hi (b : Bool) : Integrable (fun Z => F b (shift 1 Z)) clockTapeLaw := by
    have hmap : Measure.map (shift 1) clockTapeLaw = clockTapeLaw :=
      iid_shift_law fairBitLaw 1
    have h : Integrable (F b) (Measure.map (shift 1) clockTapeLaw) := by
      rw [hmap]
      exact hFi b
    exact h.comp_aemeasurable (measurable_shift 1).aemeasurable
  have heq : (fun Z => F (Z 0) (shift 1 Z)) = fun Z =>
      (bitEvent false).indicator (fun Y => F false (shift 1 Y)) Z +
        (bitEvent true).indicator (fun Y => F true (shift 1 Y)) Z := by
    funext Z
    cases hb : Z 0 <;> simp [bitEvent, hb]
  rw [heq, integral_add ((hi false).indicator (measurableSet_bitEvent false))
    ((hi true).indicator (measurableSet_bitEvent true)),
    integral_indicator (measurableSet_bitEvent false),
    integral_indicator (measurableSet_bitEvent true),
    integral_future_on_bit false (hFm false).stronglyMeasurable,
    integral_future_on_bit true (hFm true).stronglyMeasurable]
  ring

/-- Every raw cap has the same expectation, with a proved actual-kernel
harmonic identity in place of an extracted-walk law premise. -/
theorem integral_finiteReward (H n : ℕ) (p : State) :
    (∫ Z, finiteReward H n p Z ∂clockTapeLaw) = walkSurvival n p.level := by
  induction H generalizing n p with
  | zero => simp [finiteReward]
  | succ H ih =>
      by_cases hp : p.level = 0 ∨ n = 0
      · simp [finiteReward, hp]
      · have heq : finiteReward (H + 1) n p = fun Z =>
            finiteReward H (n - directionIndicator p) (excursionStep p (Z 0)) (shift 1 Z) := by
          funext Z
          simp only [finiteReward, hp, ite_false]
        rw [heq, integral_branch_future _
          (fun b => measurable_finiteReward H _ (excursionStep p b))
          (fun b => integrable_finiteReward H _ (excursionStep p b)), ih, ih]
        exact raw_harmonic n p (fun h => hp (Or.inl h)) (fun h => hp (Or.inr h))

def departedReward (H n : ℕ) (x : OddOffset) (W : Tape) : ℝ :=
  finiteReward H n (start x W) (shift 1 W)

theorem measurable_departedReward (H n : ℕ) (x : OddOffset) :
    Measurable (departedReward H n x) := by
  have heq : departedReward H n x = fun W => if W 0 = true then
      finiteReward H n (advance ⟨0, (x : ℤ)⟩ true) (shift 1 W)
    else finiteReward H n (advance ⟨0, (x : ℤ)⟩ false) (shift 1 W) := by
    funext W
    cases hb : W 0 <;> simp [departedReward, start, hb]
  rw [heq]
  exact Measurable.ite (measurableSet_bitEvent true)
    ((measurable_finiteReward H n _).comp (measurable_shift 1))
    ((measurable_finiteReward H n _).comp (measurable_shift 1))

theorem integral_departedReward (H n : ℕ) (x : OddOffset) :
    (∫ W, departedReward H n x W ∂clockTapeLaw) = walkSurvival n 1 := by
  unfold departedReward start
  rw [integral_branch_future _ (fun b => measurable_finiteReward H n _)
    (fun b => integrable_finiteReward H n _), integral_finiteReward, integral_finiteReward]
  have h0 : (advance ⟨0, (x : ℤ)⟩ false).level = 1 := by
    simp [advance, x.property]
  have h1 : (advance ⟨0, (x : ℤ)⟩ true).level = 1 := by
    simp [advance, x.property]
  rw [h0, h1]
  ring

theorem departedReward_eventually (n : ℕ) (x : OddOffset) (W : Tape) (h : returns x W) :
    ∀ᶠ H in atTop, departedReward H n x W = if n < K x W then 1 else 0 := by
  filter_upwards [eventually_ge_atTop (firstReturn (x, W) - 1)] with H hH
  have hzero := at_firstReturn_zero x W h
  have hdecomp : H = (firstReturn (x, W) - 1) + (H - (firstReturn (x, W) - 1)) := by omega
  have hlevel : (excursionState H (start x W) (shift 1 W)).level = 0 := by
    rw [hdecomp, excursionState_zero_level_persist _ _ _ _ hzero]
    exact hzero
  rw [departedReward, finiteReward_at_return _ _ _ _ hlevel, hdecomp,
    directionCount_stable _ _ _ _ hzero]
  rfl

/-- Exact natural-deadline survival law of the actual excursion count. -/
theorem K_survival_mass (n : ℕ) (x : OddOffset) :
    clockTapeLaw.real {W | n < K x W} = walkSurvival n 1 := by
  let f : Tape → ℝ := fun W => if n < K x W then 1 else 0
  have ht : Tendsto (fun H => ∫ W, departedReward H n x W ∂clockTapeLaw) atTop
      (𝓝 (∫ W, f W ∂clockTapeLaw)) := by
    apply tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ))
      (fun H => (measurable_departedReward H n x).aestronglyMeasurable) (integrable_const 1)
    · intro H
      exact Eventually.of_forall (fun W => by
        change ‖finiteReward H n (start x W) (shift 1 W)‖ ≤ 1
        rw [Real.norm_eq_abs, abs_of_nonneg (finiteReward_bounds H n _ _).1]
        exact (finiteReward_bounds H n _ _).2)
    · filter_upwards [returns_ae x] with W hW
      apply Tendsto.congr' (Filter.EventuallyEq.symm (departedReward_eventually n x W hW))
      exact tendsto_const_nhds
  simp only [integral_departedReward] at ht
  have hm : MeasurableSet {W : Tape | n < K x W} :=
    (measurable_K x) (show MeasurableSet {k : ℕ | n < k} from (Set.to_countable _).measurableSet)
  have hf : f = ({W | n < K x W}).indicator (fun _ => (1 : ℝ)) := by
    funext W
    simp [f, Set.indicator]
  have hint : (∫ W, f W ∂clockTapeLaw) = clockTapeLaw.real {W | n < K x W} := by
    rw [hf]
    change (∫ W, {W | n < K x W}.indicator (1 : Tape → ℝ) W ∂clockTapeLaw) = _
    exact integral_indicator_one hm
  rw [hint] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

theorem walk_expect_survival (n s : ℕ) :
    Binary.expect walkStep n (fun s => if s = 0 then 0 else 1) s = walkSurvival n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
      rw [Binary.expect_succ]
      simp only [Binary.avg, ih]
      by_cases hs : s = 0
      · subst s
        simp [walkStep, walkSurvival_zero]
      · simp only [walkSurvival, Binary.survival, hs, ite_false, Binary.avg]

/-- The killed simple walk's level is the literal height of a safe prefix.
An unsafe prefix has already been killed and remains at zero. -/
theorem walk_level_prefix (n : ℕ) (Z : Tape) :
    driverRun walkStep n 1 Z =
      if N04WalkReflection.safe (N04WalkReflection.prefixWord n Z) then
        1 + n - 2 * N04WalkReflection.downs (N04WalkReflection.prefixWord n Z) else 0 := by
  induction n with
  | zero => simp [driverRun, N04WalkReflection.prefixWord, N04WalkReflection.safe,
      N04WalkReflection.downs]
  | succ n ih =>
      rw [driverRun_succ_end, ih, N04WalkReflection.prefixWord_succ]
      by_cases hs : N04WalkReflection.safe (N04WalkReflection.prefixWord n Z)
      · have hb := N04WalkReflection.safe_total_bound _ hs
        rw [N04WalkReflection.prefixWord_length] at hb
        have hl : 1 + n - 2 * N04WalkReflection.downs (N04WalkReflection.prefixWord n Z) ≠ 0 := by omega
        rw [ite_eq_left hs]
        cases hz : Z n <;>
          simp only [walkStep, hl, Bool.false_eq_true,
            ↓reduceIte, N04WalkReflection.safe, hs, true_and,
            N04WalkReflection.downs, List.length_cons, N04WalkReflection.prefixWord_length] <;>
          split_ifs <;> omega
      · simp [walkStep, hs, N04WalkReflection.safe]

theorem walk_positive_iff_survival (n : ℕ) (Z : Tape) :
    driverRun walkStep n 1 Z ≠ 0 ↔ Z ∈ N04WalkReflection.survivalEvent n := by
  rw [walk_level_prefix, N04WalkReflection.mem_survivalEvent]
  by_cases hs : N04WalkReflection.safe (N04WalkReflection.prefixWord n Z)
  · have hb := N04WalkReflection.safe_total_bound _ hs
    rw [N04WalkReflection.prefixWord_length] at hb
    simp only [hs, ite_true, iff_true]
    omega
  · simp [hs]

theorem walkSurvival_reflection (n : ℕ) :
    walkSurvival n 1 = clockTapeLaw.real (N04WalkReflection.survivalEvent n) := by
  rw [← walk_expect_survival, ← integral_driverRun]
  have heq : (fun Z : Tape => if driverRun walkStep n 1 Z = 0 then (0 : ℝ) else 1) =
      (N04WalkReflection.survivalEvent n).indicator (fun _ => (1 : ℝ)) := by
    funext Z
    by_cases hz : driverRun walkStep n 1 Z = 0
    · have hs : Z ∉ N04WalkReflection.survivalEvent n := by
        simpa [hz] using (walk_positive_iff_survival n Z).symm
      simp [hz, hs]
    · have hs := (walk_positive_iff_survival n Z).mp hz
      simp [hz, hs]
  rw [heq]
  change (∫ Z, (N04WalkReflection.survivalEvent n).indicator (1 : Tape → ℝ) Z
    ∂clockTapeLaw) = _
  exact integral_indicator_one (N04WalkReflection.measurableSet_survivalEvent n)

theorem K_even_survival_mass (m : ℕ) (x : OddOffset) :
    clockTapeLaw.real {W | 2 * m < K x W} = N04WalkAsymptotic.centralProbability m := by
  rw [K_survival_mass, walkSurvival_reflection, N04WalkReflection.survival_even_real_mass]

theorem shifted_deadline_iff (x : OddOffset) (W : Tape) (h : returns x W)
    (t : ℝ) (ht : 0 ≤ t) :
    t < (K x W : ℝ) + 1 ↔ 2 * N04WalkAsymptotic.halfFloor t < K x W := by
  have hodd := K_odd x W h
  have hlo := (N04WalkAsymptotic.halfFloor_error ht).1
  have hup : t < 2 * (N04WalkAsymptotic.halfFloor t : ℝ) + 2 := by
    have hf := Nat.lt_floor_add_one (t / 2)
    change t / 2 < (N04WalkAsymptotic.halfFloor t : ℝ) + 1 at hf
    linarith
  constructor
  · intro hlt
    by_contra hge
    have hn : K x W + 1 ≤ 2 * N04WalkAsymptotic.halfFloor t := by omega
    have hr : (K x W : ℝ) + 1 ≤ 2 * (N04WalkAsymptotic.halfFloor t : ℝ) := by
      exact_mod_cast hn
    linarith
  · intro hlt
    have hn : 2 * N04WalkAsymptotic.halfFloor t + 2 ≤ K x W + 1 := by omega
    have hr : 2 * (N04WalkAsymptotic.halfFloor t : ℝ) + 2 ≤ (K x W : ℝ) + 1 := by
      exact_mod_cast hn
    linarith

/-- Canonical exact tail producer, uniform in every signed odd departure.
The null nonreturn totalization is removed only using the actual return law. -/
theorem actual_shifted_walk_reflection (x : OddOffset) (t : ℝ) (ht : 0 ≤ t) :
    clockTapeLaw.real {W | t < (K x W : ℝ) + 1} =
      N04WalkAsymptotic.centralProbability (N04WalkAsymptotic.halfFloor t) := by
  have heq : {W | t < (K x W : ℝ) + 1} =ᵐ[clockTapeLaw]
      {W | 2 * N04WalkAsymptotic.halfFloor t < K x W} := by
    filter_upwards [returns_ae x] with W hW
    exact shifted_deadline_iff x W hW t ht
  rw [measureReal_congr heq, K_even_survival_mass]

theorem actual_shifted_walk_tail_limit (x : OddOffset) :
    Tendsto (fun t : ℝ => Real.sqrt t * clockTapeLaw.real {W | t < (K x W : ℝ) + 1})
      atTop (𝓝 (Real.sqrt (2 / Real.pi))) :=
  N04WalkAsymptotic.shifted_walk_tail_limit clockTapeLaw (K x)
    (actual_shifted_walk_reflection x)

end
end Collatz.N04DirectionExtraction
