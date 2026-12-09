import Collatz.N04EpochLevelLaw
import Collatz.N04ActualEpochDefect

/-!
# Full-state extraction of the actual positive next epoch

The observer takes one raw bit before stopping at physical level zero or a
true integer epoch. Its total raw cap is `H+1`. Arbitrary bounded signed
integer-state rewards are identified with the literal positive epoch cuts;
their limit is the defective actual restart integral. No offset refresh,
compact stationarity, FC, or final N04 premise is used.
-/

namespace Collatz.N04FullStateReturnExtraction

noncomputable section

open Set MeasureTheory Filter
open Collatz.ShortcutPair Collatz.N04ClockMartingale Collatz.N04StoppedFreshTape
open Collatz.N04ExcursionProcess Collatz.N04EpochExtraction Collatz.N04EpochRestartLaw
open Collatz.N04EpochTransition Collatz.N04ConsecutiveEpochLaw
open Collatz.N04EpochLevelLaw Collatz.N04ActualEpochDefect
open scoped ENNReal BigOperators Topology Classical

local instance fullReturnMeasurableState : MeasurableSpace State := ⊤

/-- No reward is paid at a killed or unfinished endpoint. -/
def fullEndpointValue (f : State → ℝ) (q : State) : ℝ :=
  if integerEpoch q then f q else 0

/-- Finite actual positive-return observer; `H` permits `H+1` raw steps. -/
def finiteFullNextEpoch (f : State → ℝ) (H : ℕ) (p : State) : ℝ :=
  Binary.avg advance (Binary.terminal advance EpochStop H
    (fun q => if integerEpoch q then f q else 0)) p

def fullStoppedEndpoint (f : State → ℝ) : ℕ → State → Tape → ℝ
  | 0, p, _ => fullEndpointValue f p
  | H + 1, p, Z => if EpochStop p then fullEndpointValue f p else
      fullStoppedEndpoint f H (advance p (Z 0)) (shift 1 Z)

def fullNextEndpoint (f : State → ℝ) (H : ℕ) (p : State) (Z : Tape) : ℝ :=
  fullStoppedEndpoint f H (advance p (Z 0)) (shift 1 Z)

theorem fullEndpointValue_abs_le {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ q, |f q| ≤ B) (p : State) : |fullEndpointValue f p| ≤ B := by
  unfold fullEndpointValue
  split_ifs
  · exact hf p
  · simpa only [abs_zero] using hB

def fullFirstCutValue (f : State → ℝ) (p : State) (k : ℕ) (Z : Tape) : ℝ :=
  (epochCut p 0 k).indicator (fun W => f (excursionState k p W)) Z

def fullPositiveCutValue (f : State → ℝ) (p : State) (k : ℕ) (Z : Tape) : ℝ :=
  (epochCut p 1 (k + 1)).indicator
    (fun W => f (excursionState (k + 1) p W)) Z

theorem fullFirstCutValue_zero (f : State → ℝ) (p : State) (Z : Tape) :
    fullFirstCutValue f p 0 Z = fullEndpointValue f p := by
  by_cases hp : integerEpoch p <;> simp [fullFirstCutValue, epochCut, fullEndpointValue, hp]

theorem fullFirstCutValue_succ_of_stop (f : State → ℝ) (p : State) (k : ℕ) (Z : Tape)
    (hp : EpochStop p) : fullFirstCutValue f p (k + 1) Z = 0 := by
  have hcut : Z ∉ epochCut p 0 (k + 1) := by
    rcases hp with hzero | hepoch
    · intro h
      have he := h.1
      change integerEpoch (excursionState (k + 1) p Z) at he
      rw [excursionState_zero_level _ p Z hzero] at he
      exact epoch_false_at_zero p hzero he
    · intro h
      have hm := epochCount_mono p Z (show 1 ≤ k + 1 by omega)
      change epochCount 1 p Z ≤ epochCount (k + 1) p Z at hm
      rw [epochCount_one, show epochIndicator p = 1 from ite_eq_left hepoch, h.2] at hm
      omega
  exact Set.indicator_of_notMem hcut _

theorem fullFirstCutValue_succ_of_continue (f : State → ℝ) (p : State) (k : ℕ) (Z : Tape)
    (hp : ¬EpochStop p) :
    fullFirstCutValue f p (k + 1) Z = fullFirstCutValue f (advance p (Z 0)) k (shift 1 Z) := by
  have hp0 : 0 < p.level := Nat.pos_of_ne_zero (fun h => hp (Or.inl h))
  have hpe : ¬integerEpoch p := fun h => hp (Or.inr h)
  have hc := first_step_cut_shift p 0 k Z hp0
  rw [show epochIndicator p = 0 from ite_eq_right hpe, Nat.zero_add] at hc
  by_cases hz : Z ∈ epochCut p 0 (k + 1)
  · have hs := hc.mp hz
    rw [fullFirstCutValue, Set.indicator_of_mem hz, fullFirstCutValue, Set.indicator_of_mem hs]
    have he : excursionState (k + 1) p Z =
        excursionState k (advance p (Z 0)) (shift 1 Z) := by
      rw [excursionState]
      simp only [excursionStep, Nat.ne_of_gt hp0, ite_false]
    rw [he]
  · have hs := fun h => hz (hc.mpr h)
    rw [fullFirstCutValue, Set.indicator_of_notMem hz, fullFirstCutValue, Set.indicator_of_notMem hs]

/-- Exact finite first-arrival trace, valid even at the killed boundary. -/
theorem fullStoppedEndpoint_eq_first_cut_sum (f : State → ℝ) (H : ℕ) (p : State) (Z : Tape) :
    fullStoppedEndpoint f H p Z = ∑ k ∈ Finset.range (H + 1), fullFirstCutValue f p k Z := by
  induction H generalizing p Z with
  | zero => simpa only [Nat.zero_add, Finset.sum_range_one, fullStoppedEndpoint] using
      (fullFirstCutValue_zero f p Z).symm
  | succ H ih =>
      rw [Finset.sum_range_succ']
      by_cases hp : EpochStop p
      · rw [fullStoppedEndpoint, ite_eq_left hp]
        simp_rw [fullFirstCutValue_succ_of_stop f p _ Z hp]
        simp only [Finset.sum_const_zero, zero_add, fullFirstCutValue_zero]
      · rw [fullStoppedEndpoint, ite_eq_right hp, ih]
        simp_rw [fullFirstCutValue_succ_of_continue f p _ Z hp]
        have hz : fullFirstCutValue f p 0 Z = 0 := by
          rw [fullFirstCutValue_zero]
          have hpe : ¬integerEpoch p := fun h => hp (Or.inr h)
          simp only [fullEndpointValue, hpe, ite_false]
        rw [hz, add_zero]

theorem fullPositiveCutValue_shift (f : State → ℝ) (p : State) (k : ℕ) (Z : Tape)
    (hp : integerEpoch p) :
    fullPositiveCutValue f p k Z = fullFirstCutValue f (advance p (Z 0)) k (shift 1 Z) := by
  have hc := first_step_cut_shift p 0 k Z (epoch_positive p hp)
  rw [show epochIndicator p = 1 from ite_eq_left hp, Nat.add_zero] at hc
  by_cases hz : Z ∈ epochCut p 1 (k + 1)
  · rw [fullPositiveCutValue, Set.indicator_of_mem hz, fullFirstCutValue,
      Set.indicator_of_mem (hc.mp hz)]
    have he : excursionState (k + 1) p Z =
        excursionState k (advance p (Z 0)) (shift 1 Z) := by
      rw [excursionState]
      simp only [excursionStep, Nat.ne_of_gt (epoch_positive p hp), ite_false]
    rw [he]
  · rw [fullPositiveCutValue, Set.indicator_of_notMem hz, fullFirstCutValue,
      Set.indicator_of_notMem (fun h => hz (hc.mpr h))]

/-- The original finite endpoint observer has exactly the same raw cap and
first-positive epoch index as the chronological cut sum. -/
theorem fullNextEndpoint_eq_positive_cut_sum (f : State → ℝ) (H : ℕ) (p : State) (Z : Tape)
    (hp : integerEpoch p) :
    fullNextEndpoint f H p Z = ∑ k ∈ Finset.range (H + 1), fullPositiveCutValue f p k Z := by
  rw [fullNextEndpoint, fullStoppedEndpoint_eq_first_cut_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact (fullPositiveCutValue_shift f p k Z hp).symm

theorem fullStoppedEndpoint_abs_le {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ j, |f j| ≤ B) (H : ℕ) (p : State) (Z : Tape) :
    |fullStoppedEndpoint f H p Z| ≤ B := by
  induction H generalizing p Z with
  | zero => exact fullEndpointValue_abs_le hB hf p
  | succ H ih =>
      by_cases hp : EpochStop p
      · simpa only [fullStoppedEndpoint, hp, ite_true] using fullEndpointValue_abs_le hB hf p
      · simpa only [fullStoppedEndpoint, hp, ite_false] using
          ih (advance p (Z 0)) (N04StoppedFreshTape.shift 1 Z)

theorem measurable_fullStoppedEndpoint (f : State → ℝ) (H : ℕ) (p : State) :
    Measurable (fullStoppedEndpoint f H p) := by
  induction H generalizing p with
  | zero => exact measurable_const
  | succ H ih =>
      by_cases hp : EpochStop p
      · simpa only [fullStoppedEndpoint, hp, ite_true] using
          (measurable_const : Measurable (fun _ : Tape => fullEndpointValue f p))
      · have heq : fullStoppedEndpoint f (H + 1) p = fun Z =>
          if Z 0 = true then fullStoppedEndpoint f H (advance p true)
            (N04StoppedFreshTape.shift 1 Z) else fullStoppedEndpoint f H (advance p false)
              (N04StoppedFreshTape.shift 1 Z) := by
          funext Z
          cases h : Z 0 <;> simp only [fullStoppedEndpoint, hp, ite_false, h, ite_true,
            Bool.false_eq_true]
        rw [heq]
        exact Measurable.ite (measurableSet_bitEvent true)
          ((ih (advance p true)).comp (N04StoppedFreshTape.measurable_shift 1))
          ((ih (advance p false)).comp (N04StoppedFreshTape.measurable_shift 1))

/-- The binary terminal is the expectation of the same actual chronological
stopped endpoint. This identifies the observer, not only its level algebra. -/
theorem integral_fullStoppedEndpoint {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ j, |f j| ≤ B) (H : ℕ) (p : State) :
    (∫ Z, fullStoppedEndpoint f H p Z ∂clockTapeLaw) =
      Binary.terminal advance EpochStop H (fullEndpointValue f) p := by
  induction H generalizing p with
  | zero => simp only [fullStoppedEndpoint, Binary.terminal, integral_const,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  | succ H ih =>
      by_cases hp : EpochStop p
      · simp only [fullStoppedEndpoint, hp, ite_true, Binary.terminal, integral_const,
          measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      · simp only [fullStoppedEndpoint, hp, ite_false]
        rw [integral_firstbit_mix
          (fun b => fullStoppedEndpoint f H (advance p b))
          (fun b => measurable_fullStoppedEndpoint f H (advance p b))
          (fun b Z => fullStoppedEndpoint_abs_le hB hf H (advance p b) Z), ih, ih]
        simp only [Binary.terminal, hp, ite_false, Binary.avg]

/-- Exact tape-law realization of the finite positive next-epoch reward. -/
theorem integral_fullNextEndpoint {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ j, |f j| ≤ B) (H : ℕ) (p : State) :
    (∫ Z, fullNextEndpoint f H p Z ∂clockTapeLaw) = finiteFullNextEpoch f H p := by
  unfold fullNextEndpoint
  rw [integral_firstbit_mix
    (fun b => fullStoppedEndpoint f H (advance p b))
    (fun b => measurable_fullStoppedEndpoint f H (advance p b))
    (fun b Z => fullStoppedEndpoint_abs_le hB hf H (advance p b) Z),
    integral_fullStoppedEndpoint hB hf, integral_fullStoppedEndpoint hB hf]
  rfl

theorem fullStoppedEndpoint_nonneg {f : State → ℝ} (hf : ∀ j, 0 ≤ f j)
    (H : ℕ) (p : State) (Z : Tape) : 0 ≤ fullStoppedEndpoint f H p Z := by
  induction H generalizing p Z with
  | zero =>
      unfold fullStoppedEndpoint fullEndpointValue
      split_ifs <;> first | exact hf _ | exact le_rfl
  | succ H ih =>
      rw [fullStoppedEndpoint]
      split_ifs
      · unfold fullEndpointValue
        split_ifs <;> first | exact hf _ | exact le_rfl
      · exact ih _ _

theorem measurable_fullNextEndpoint (f : State → ℝ) (H : ℕ) (p : State) :
    Measurable (fullNextEndpoint f H p) := by
  have heq : fullNextEndpoint f H p = fun Z => if Z 0 = true then
      fullStoppedEndpoint f H (advance p true) (shift 1 Z) else
        fullStoppedEndpoint f H (advance p false) (shift 1 Z) := by
    funext Z
    cases h : Z 0 <;> simp [fullNextEndpoint, h]
  rw [heq]
  exact Measurable.ite (measurableSet_bitEvent true)
    ((measurable_fullStoppedEndpoint f H (advance p true)).comp (measurable_shift 1))
    ((measurable_fullStoppedEndpoint f H (advance p false)).comp (measurable_shift 1))

theorem integrable_fullNextEndpoint {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ j, |f j| ≤ B) (H : ℕ) (p : State) : Integrable (fullNextEndpoint f H p) clockTapeLaw := by
  apply Integrable.of_bound (measurable_fullNextEndpoint f H p).aestronglyMeasurable B
  exact Eventually.of_forall (fun Z => by
    rw [Real.norm_eq_abs]
    exact fullStoppedEndpoint_abs_le hB hf H (advance p (Z 0)) (shift 1 Z))

/-- Exact expectation/cut identity for nonnegative bounded real tests. -/
theorem finite_full_positive_cut_reward_eq {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ j, |f j| ≤ B) (hnonneg : ∀ j, 0 ≤ f j) (H : ℕ) (p : State)
    (hp : integerEpoch p) :
    (∑ k ∈ Finset.range (H + 1), cutReward p 1 (k + 1)
      (fun q => ENNReal.ofReal (f q))) =
        ENNReal.ofReal (finiteFullNextEpoch f H p) := by
  have hpoint (Z : Tape) : ENNReal.ofReal (fullNextEndpoint f H p Z) =
      ∑ k ∈ Finset.range (H + 1), (epochCut p 1 (k + 1)).indicator
        (fun W => ENNReal.ofReal (f (excursionState (k + 1) p W))) Z := by
    rw [fullNextEndpoint_eq_positive_cut_sum f H p Z hp,
      ENNReal.ofReal_sum_of_nonneg (fun k _ => by
        by_cases hz : Z ∈ epochCut p 1 (k + 1)
        · simpa only [fullPositiveCutValue, Set.indicator_of_mem hz] using hnonneg
            (excursionState (k + 1) p Z)
        · simp only [fullPositiveCutValue, Set.indicator_of_notMem hz, le_refl])]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hz : Z ∈ epochCut p 1 (k + 1)
    · simp only [fullPositiveCutValue, Set.indicator_of_mem hz]
    · simp only [fullPositiveCutValue, Set.indicator_of_notMem hz, ENNReal.ofReal_zero]
  have hm (k : ℕ) : Measurable ((epochCut p 1 (k + 1)).indicator
      (fun W => ENNReal.ofReal (f (excursionState (k + 1) p W)))) :=
    ((measurable_from_top (f := fun q => ENNReal.ofReal (f q))).comp
      (measurable_excursionState (k + 1) p)).indicator (measurableSet_epochCut p 1 (k + 1))
  calc
    _ = ∫⁻ Z, ENNReal.ofReal (fullNextEndpoint f H p Z) ∂clockTapeLaw := by
      simp_rw [hpoint]
      rw [lintegral_finsetSum (Finset.range (H + 1)) (fun k _ => hm k)]
      apply Finset.sum_congr rfl
      intro k _
      exact (lintegral_indicator (measurableSet_epochCut p 1 (k + 1))
        (fun W => ENNReal.ofReal (f (excursionState (k + 1) p W)))).symm
    _ = ENNReal.ofReal (∫ Z, fullNextEndpoint f H p Z ∂clockTapeLaw) :=
      (ofReal_integral_eq_lintegral_ofReal (integrable_fullNextEndpoint hB hf H p)
        (Eventually.of_forall (fun Z => fullStoppedEndpoint_nonneg hnonneg H
          (advance p (Z 0)) (shift 1 Z)))).symm
    _ = ENNReal.ofReal (finiteFullNextEpoch f H p) := by rw [integral_fullNextEndpoint hB hf]

theorem integrable_fullPositiveCutValue {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ q, |f q| ≤ B) (p : State) (k : ℕ) :
    Integrable (fullPositiveCutValue f p k) clockTapeLaw := by
  have hm : Measurable (fun W => f (excursionState (k + 1) p W)) :=
    (measurable_from_top (f := f)).comp (measurable_excursionState (k + 1) p)
  apply Integrable.of_bound
    (hm.indicator (measurableSet_epochCut p 1 (k + 1))).aestronglyMeasurable B
  exact Eventually.of_forall (fun Z => by
    rw [Real.norm_eq_abs]
    by_cases hz : Z ∈ epochCut p 1 (k + 1)
    · simpa only [fullPositiveCutValue, Set.indicator_of_mem hz] using
        hf (excursionState (k + 1) p Z)
    · simpa only [fullPositiveCutValue, Set.indicator_of_notMem hz, abs_zero] using hB)

/-- Bounded signed full-state rewards have the exact finite positive cut sum. -/
theorem finiteFullNextEpoch_eq_cut_sum {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ q, |f q| ≤ B) (H : ℕ) (p : State) (hp : integerEpoch p) :
    finiteFullNextEpoch f H p = ∑ k ∈ Finset.range (H + 1),
      ∫ Z in epochCut p 1 (k + 1), f (excursionState (k + 1) p Z) ∂clockTapeLaw := by
  rw [← integral_fullNextEndpoint hB hf]
  have heq : fullNextEndpoint f H p =
      fun Z => ∑ k ∈ Finset.range (H + 1), fullPositiveCutValue f p k Z :=
    funext (fun Z => fullNextEndpoint_eq_positive_cut_sum f H p Z hp)
  rw [heq, integral_finsetSum _ (fun k _ => integrable_fullPositiveCutValue hB hf p k)]
  apply Finset.sum_congr rfl
  intro k _
  exact integral_indicator (measurableSet_epochCut p 1 (k + 1))

theorem finiteFullNextEpoch_nonneg {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ q, |f q| ≤ B) (hf0 : ∀ q, 0 ≤ f q) (H : ℕ) (p : State) :
    0 ≤ finiteFullNextEpoch f H p := by
  rw [← integral_fullNextEndpoint hB hf]
  exact integral_nonneg (fun Z => fullStoppedEndpoint_nonneg hf0 H
    (advance p (Z 0)) (shift 1 Z))

theorem finiteFullNextEpoch_add (f g : State → ℝ) (H : ℕ) (p : State) :
    finiteFullNextEpoch (fun q => f q + g q) H p =
      finiteFullNextEpoch f H p + finiteFullNextEpoch g H p := by
  have heq : fullEndpointValue (fun q => f q + g q) =
      fun q => fullEndpointValue f q + fullEndpointValue g q := by
    funext q
    unfold fullEndpointValue
    split_ifs <;> simp
  change Binary.avg advance
      (Binary.terminal advance EpochStop H (fullEndpointValue (fun q => f q + g q))) p =
    Binary.avg advance (Binary.terminal advance EpochStop H (fullEndpointValue f)) p +
      Binary.avg advance (Binary.terminal advance EpochStop H (fullEndpointValue g)) p
  rw [heq]
  unfold Binary.avg
  rw [terminal_add, terminal_add]
  ring

/-- Nonnegative bounded full-state extraction is the monotone positive-cut
limit. Its limiting integral is finite, so `toReal` loses no mass. -/
theorem finiteFullNextEpoch_tendsto_restartIntegral_nonneg
    {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ q, |f q| ≤ B)
    (hf0 : ∀ q, 0 ≤ f q) (p : State) (hp : integerEpoch p) :
    Tendsto (fun H => finiteFullNextEpoch f H p) atTop (𝓝 (restartIntegral f p)) := by
  let a (k : ℕ) := cutReward p 1 (k + 1) (fun q => ENNReal.ofReal (f q))
  have hsum := (CompleteLattice.summable (f := a)).tendsto_sum_tsum_nat.comp
    (tendsto_add_atTop_nat 1)
  have hr : ENNReal.ofReal (restartIntegral f p) = ∑' k, a k := by
    rw [first_positive_reward_sum]
    exact ofReal_integral_eq_lintegral_ofReal (integrable_epoch_test p 1 f B hf)
      (Eventually.of_forall hf0)
  have hfinite : (∑' k, a k) ≠ ∞ := by
    rw [← hr]
    exact ENNReal.ofReal_ne_top
  have hlimit := (ENNReal.tendsto_toReal hfinite).comp hsum
  have hnonneg : 0 ≤ restartIntegral f p := integral_nonneg hf0
  rw [← hr, ENNReal.toReal_ofReal hnonneg] at hlimit
  apply hlimit.congr'
  exact Eventually.of_forall (fun H => by
    change (∑ k ∈ Finset.range (H + 1), a k).toReal = finiteFullNextEpoch f H p
    dsimp only [a]
    rw [finite_full_positive_cut_reward_eq hB hf hf0 H p hp,
      ENNReal.toReal_ofReal (finiteFullNextEpoch_nonneg hB hf hf0 H p)])

/-- Arbitrary bounded signed full-state rewards converge to the actual
defective restart law. The only start guard is a true integer epoch. -/
theorem finiteFullNextEpoch_tendsto_restartIntegral
    {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B) (hf : ∀ q, |f q| ≤ B)
    (p : State) (hp : integerEpoch p) :
    Tendsto (fun H => finiteFullNextEpoch f H p) atTop (𝓝 (restartIntegral f p)) := by
  have hg0 (q : State) : 0 ≤ f q + B := by linarith [(abs_le.mp (hf q)).1]
  have hg (q : State) : |f q + B| ≤ 2 * B := by
    have h := abs_add_le (f q) B
    rw [abs_of_nonneg hB] at h
    linarith [hf q]
  have hc (q : State) : |B| ≤ B := by rw [abs_of_nonneg hB]
  have hs := finiteFullNextEpoch_tendsto_restartIntegral_nonneg
    (by positivity : 0 ≤ 2 * B) hg hg0 p hp
  have ht := finiteFullNextEpoch_tendsto_restartIntegral_nonneg hB hc (fun _ => hB) p hp
  have hrestart : restartIntegral (fun q => f q + B) p =
      restartIntegral f p + restartIntegral (fun _ => B) p := by
    exact integral_add (integrable_epoch_test p 1 f B hf)
      (integrable_epoch_test p 1 (fun _ => B) B hc)
  have hlimit := hs.sub ht
  rw [hrestart, add_sub_cancel_right] at hlimit
  apply hlimit.congr'
  exact Eventually.of_forall (fun H => by
    change finiteFullNextEpoch (fun q => f q + B) H p -
      finiteFullNextEpoch (fun _ => B) H p = finiteFullNextEpoch f H p
    rw [finiteFullNextEpoch_add]
    ring)

end
end Collatz.N04FullStateReturnExtraction
