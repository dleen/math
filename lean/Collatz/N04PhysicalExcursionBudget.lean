import Collatz.N04ExcursionTruncatedBudget
import Collatz.N04DeparturePayloads

/-!
# The literal first-return truncated budget

The finite positive-clock budget pays the genuine first raw return from an
odd signed level-zero departure, including its departure step. The observer
is totalized only on the null nonreturn set, and no count moment is assumed.
-/

namespace Collatz.N04PhysicalExcursionBudget

noncomputable section

open Set MeasureTheory Function
open Collatz.ShortcutPair Collatz.N04ClockMartingale
open Collatz.N04ExcursionProcess Collatz.N04EpochExtraction
open Collatz.N04ExcursionTruncatedBudget Collatz.N04StoppedFreshTape
open Collatz.N04StoppedHoldingMoments Collatz.N04DeparturePayloads
open Collatz.N04AEDepartureLawTransfer Collatz.N04RandomSumComposition
open scoped Classical BigOperators

theorem positive_clock_eq_min (N r : ℕ) (p : State) (W : Tape)
    (hzero : (excursionState r p W).level = 0)
    (hpos : ∀ k < r, 0 < (excursionState k p W).level) :
    pathCount positiveTimeReward N p W = (min N r : ℕ) := by
  induction N generalizing r p W with
  | zero => simp [pathCount]
  | succ N ih =>
    cases r with
    | zero =>
      have hp : p.level = 0 := hzero
      rw [Nat.min_zero, Nat.cast_zero]
      exact pathCount_boundary (reward := positiveTimeReward)
        (fun q hq => by simp [positiveTimeReward, hq]) _ _ hp W
    | succ r =>
      have hp : 0 < p.level := hpos 0 (by omega)
      have hs := ih r (excursionStep p (W 0)) (shift 1 W) hzero
        (fun k hk => hpos (k + 1) (by omega))
      have hmin : min (N + 1) (r + 1) = min N r + 1 := by omega
      simp only [pathCount, positiveTimeReward, Nat.ne_of_gt hp, ite_false, hs,
        hmin, Nat.cast_add, Nat.cast_one]
      ring

theorem departed_state_matches_first_return (x : OddOffset) (W : Tape) (k : ℕ)
    (hk : k + 1 ≤ firstReturn (x, W)) :
    excursionState k (departedState (x : ℤ) W) (shift 1 W) = rawFutureState x (k + 1) W := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hi := ih (by omega)
    have hp := firstReturn_intermediate_positive x W (by omega : 0 < k + 1)
      (by omega : k + 1 < firstReturn (x, W))
    rw [excursionState_succ_end, hi]
    simp only [excursionStep, Nat.ne_of_gt hp, ite_false]
    unfold rawFutureState
    conv_rhs => rw [driverRun_succ_end]
    simp only [shift, Nat.add_comm 1 k]

def departedPositiveClock (N : ℕ) (x : OddOffset) (W : Tape) : ℝ :=
  1 + pathCount positiveTimeReward N (departedState (x : ℤ) W) (shift 1 W)

theorem departedPositiveClock_nonneg (N : ℕ) (x : OddOffset) (W : Tape) :
    0 ≤ departedPositiveClock N x W := by
  have hp := (pathCount_nonneg_le positiveTimeReward_bounds N
    (departedState (x : ℤ) W) (shift 1 W)).1
  unfold departedPositiveClock
  linarith

theorem truncated_first_return_le_clock {t : ℝ} (_ht : 0 < t)
    (x : OddOffset) (W : Tape) (hret : returns x W) :
    truncatedLength excursionLength t x W ≤ departedPositiveClock (Nat.ceil t) x W := by
  unfold truncatedLength
  split_ifs with hsmall
  · have hr := firstReturn_spec x W hret
    have hr2 := firstReturn_ge_two x W hret
    have hsub : firstReturn (x, W) - 1 + 1 = firstReturn (x, W) := by omega
    have hzero : (excursionState (firstReturn (x, W) - 1)
        (departedState (x : ℤ) W) (shift 1 W)).level = 0 := by
      rw [departed_state_matches_first_return x W _ (by omega), hsub]
      exact hr.2
    have hpos : ∀ k < firstReturn (x, W) - 1,
        0 < (excursionState k (departedState (x : ℤ) W) (shift 1 W)).level := by
      intro k hk
      rw [departed_state_matches_first_return x W k (by omega)]
      exact firstReturn_intermediate_positive x W (by omega) (by omega)
    have hcap : firstReturn (x, W) ≤ Nat.ceil t := by
      have hh : (firstReturn (x, W) : ℝ) ≤ (Nat.ceil t : ℝ) :=
        hsmall.trans (Nat.le_ceil t)
      exact_mod_cast hh
    unfold departedPositiveClock excursionLength
    rw [positive_clock_eq_min _ _ _ _ hzero hpos, Nat.min_eq_right (by omega)]
    have hcast : ((firstReturn (x, W) - 1 : ℕ) : ℝ) + 1 = (firstReturn (x, W) : ℝ) := by
      exact_mod_cast hsub
    linarith
  · exact departedPositiveClock_nonneg _ _ _

theorem integral_departedPositiveClock (N : ℕ) (x : OddOffset) :
    (∫ W, departedPositiveClock N x W ∂clockTapeLaw) = 1 +
      ((∫ W, pathCount positiveTimeReward N (advance ⟨0, (x : ℤ)⟩ false) W ∂clockTapeLaw) +
        (∫ W, pathCount positiveTimeReward N (advance ⟨0, (x : ℤ)⟩ true) W ∂clockTapeLaw)) / 2 := by
  let F (b : Bool) := pathCount positiveTimeReward N (advance ⟨0, (x : ℤ)⟩ b)
  have hm (b : Bool) : Measurable (F b) := measurable_pathCount _ _ _
  have hi (b : Bool) : Integrable (fun W => F b (shift 1 W)) clockTapeLaw := by
    apply Integrable.of_bound ((hm b).comp (measurable_shift 1)).aestronglyMeasurable (N : ℝ)
    exact ae_of_all _ (fun W => by
      change ‖pathCount positiveTimeReward N (advance ⟨0, (x : ℤ)⟩ b) (shift 1 W)‖ ≤ (N : ℝ)
      rw [Real.norm_eq_abs, abs_of_nonneg (pathCount_nonneg_le positiveTimeReward_bounds N _ _).1]
      exact (pathCount_nonneg_le positiveTimeReward_bounds N _ _).2)
  have heq : departedPositiveClock N x = fun W => 1 +
      (bitEvent false).indicator (fun Y => F false (shift 1 Y)) W +
      (bitEvent true).indicator (fun Y => F true (shift 1 Y)) W := by
    funext W
    cases hb : W 0 <;> simp [departedPositiveClock, departedState, bitEvent, hb, F]
  rw [heq]
  have hIf := (hi false).indicator (measurableSet_bitEvent false)
  have hIt := (hi true).indicator (measurableSet_bitEvent true)
  have hadd := integral_add ((integrable_const (1 : ℝ)).add hIf) hIt
  change (∫ W, 1 + (bitEvent false).indicator (fun Y => F false (shift 1 Y)) W +
    (bitEvent true).indicator (fun Y => F true (shift 1 Y)) W ∂clockTapeLaw) = _ at hadd
  rw [hadd]
  simp only [Pi.add_apply]
  have hadd' := integral_add (integrable_const (1 : ℝ)) hIf
  change (∫ W, 1 + (bitEvent false).indicator (fun Y => F false (shift 1 Y)) W ∂clockTapeLaw) = _ at hadd'
  rw [hadd',
    integral_indicator (measurableSet_bitEvent false),
    integral_indicator (measurableSet_bitEvent true),
    integral_future_on_bit false (hm false).stronglyMeasurable,
    integral_future_on_bit true (hm true).stronglyMeasurable]
  simp only [integral_const, measureReal_def, measure_univ, ENNReal.toReal_one, one_smul, F]
  ring

theorem integrable_departedPositiveClock (N : ℕ) (x : OddOffset) :
    Integrable (departedPositiveClock N x) clockTapeLaw := by
  have hm : Measurable (departedPositiveClock N x) := by
    have hf := (measurable_pathCount positiveTimeReward N (advance ⟨0, (x : ℤ)⟩ false)).comp
      (measurable_shift 1)
    have ht := (measurable_pathCount positiveTimeReward N (advance ⟨0, (x : ℤ)⟩ true)).comp
      (measurable_shift 1)
    have heq : departedPositiveClock N x = fun W => 1 +
        if W 0 = true then pathCount positiveTimeReward N (advance ⟨0, (x : ℤ)⟩ true) (shift 1 W)
        else pathCount positiveTimeReward N (advance ⟨0, (x : ℤ)⟩ false) (shift 1 W) := by
      funext W
      cases hb : W 0 <;> simp [departedPositiveClock, departedState, hb]
    rw [heq]
    exact measurable_const.add (Measurable.ite (measurableSet_bitEvent true) ht hf)
  apply Integrable.of_bound hm.aestronglyMeasurable (1 + (N : ℝ))
  exact ae_of_all _ (fun W => by
    rw [Real.norm_eq_abs, abs_of_nonneg (departedPositiveClock_nonneg N x W)]
    have hp := (pathCount_nonneg_le positiveTimeReward_bounds N
      (departedState (x : ℤ) W) (shift 1 W)).2
    unfold departedPositiveClock
    linarith)

set_option maxHeartbeats 1000000 in
theorem physical_truncated_budget {t : ℝ} (ht : 0 < t) (x : OddOffset) :
    (∫ W, truncatedLength excursionLength t x W ∂clockTapeLaw) ≤ 85 * Real.sqrt t := by
  have hm : Measurable (fun W => truncatedLength excursionLength t x W) := by
    have hl : Measurable (fun W : Tape => excursionLength x W) :=
      measurable_excursionLength.comp (measurable_const.prodMk measurable_id)
    exact Measurable.ite (measurableSet_le hl measurable_const) hl measurable_const
  have hi : Integrable (fun W => truncatedLength excursionLength t x W) clockTapeLaw := by
    apply Integrable.of_bound hm.aestronglyMeasurable t
    exact ae_of_all _ (fun W => by
      rw [Real.norm_eq_abs, abs_of_nonneg (truncatedLength_bounds ht excursionLength_nonneg x W).1]
      exact (truncatedLength_bounds ht excursionLength_nonneg x W).2)
  by_cases ht1 : 1 ≤ t
  · have hle := integral_mono_ae hi (integrable_departedPositiveClock (Nat.ceil t) x)
      (by
        filter_upwards [returns_ae x] with W hW
        exact truncated_first_return_le_clock ht x W hW)
    rw [integral_departedPositiveClock] at hle
    have hn : 0 < Nat.ceil t := Nat.ceil_pos.mpr ht
    have hb (b : Bool) :
        (∫ W, pathCount positiveTimeReward (Nat.ceil t)
          (advance ⟨0, (x : ℤ)⟩ b) W ∂clockTapeLaw) ≤ 42 * Real.sqrt (2 * (Nat.ceil t : ℝ)) := by
      have hl : (advance ⟨0, (x : ℤ)⟩ b).level = 1 := by
        cases b <;> simp [advance, x.property]
      have heq : advance ⟨0, (x : ℤ)⟩ b = ⟨1, (advance ⟨0, (x : ℤ)⟩ b).offset⟩ := by
        cases hp : advance ⟨0, (x : ℤ)⟩ b
        simp only [hp] at hl
        simp [hl]
      rw [heq]
      exact finite_actual_positive_clock (Nat.ceil t) hn _
    have hceil := Nat.ceil_lt_add_one ht.le
    have hs : Real.sqrt (2 * (Nat.ceil t : ℝ)) ≤ 2 * Real.sqrt t := by
      have hh := Real.sqrt_le_sqrt (show 2 * (Nat.ceil t : ℝ) ≤ 4 * t by linarith)
      have heq : Real.sqrt (4 * t) = 2 * Real.sqrt t := by
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4)]
        norm_num
      exact hh.trans_eq heq
    have hs1 : 1 ≤ Real.sqrt t := by
      simpa using Real.sqrt_le_sqrt ht1
    linarith [hb false, hb true]
  · have heq : (fun W => truncatedLength excursionLength t x W) =ᵐ[clockTapeLaw] fun _ => 0 := by
      filter_upwards [returns_ae x] with W hW
      have hr := firstReturn_ge_two x W hW
      have hrt : t < excursionLength x W := by
        unfold excursionLength
        have hh : (2 : ℝ) ≤ (firstReturn (x, W) : ℝ) := by exact_mod_cast hr
        linarith
      simp [truncatedLength, not_le.mpr hrt]
    rw [integral_congr_ae heq, integral_zero]
    positivity

theorem canonical_finiteDepartureLaw :
    FiniteDepartureLaw clockTapeLaw canonicalFiniteDepartureCount actualExcursionLength
      departureDeadline departureOffset (tailProbability excursionLength) 43 := by
  apply finiteDepartureLaw_from_prefix_cuts canonical_payload_source measurable_excursionLength
    (measurable_fst) (measurable_snd.fst)
    (fun j => (measurable_pi_apply j).comp measurable_snd.snd)
    actualExcursionLength_nonneg excursionLength_nonneg 43
  intro t ht x
  have hb := physical_truncated_budget ht x
  have hs := Real.sqrt_nonneg t
  linarith

end
end Collatz.N04PhysicalExcursionBudget
