import Collatz.N04EpochRestartLaw
import Collatz.N04EpochExtraction
import Collatz.N04EpochClockControl
import Collatz.N04FiniteReturnContinuity
import Collatz.ShortcutPair

/-!
# The actual first-epoch direction skeleton

The stopped system below uses the literal canonical integer `advance` and
stops at either level zero or an actual odd-level/odd-offset epoch. A first
raw step is taken separately, so the source epoch is not counted as its own
positive return. The finite endpoint test pays zero for nonarrival and retains
its bounded terminal remainder. No lazy proxy transition is assumed.

The point-start level row is obtained by harmonic extension through horizontal
holdings. Vanishing of the remainder uses the previously proved canonical
absorption theorem, not a supplied epoch recurrence or N04 tail asymptotic.
Connecting this point-start first-return observer to successive `epochLaw`
indices remains the next extraction identity.
-/

namespace Collatz.N04EpochTransition

noncomputable section

open Set MeasureTheory Filter Function
open Collatz.ShortcutPair Collatz.N04ClockMartingale Collatz.N04ExcursionProcess
open Collatz.N04EpochExtraction Collatz.N04EpochRestartLaw
open scoped Topology
open scoped Classical

/-- Killing occurs at ordinary level zero before any coast or new departure. -/
def EpochStop (p : State) : Prop := p.level = 0 ∨ integerEpoch p

/-- Harmonic extension of an epoch level test through the intervening raw
levels. It pays zero at the actual killed boundary. -/
def waitingValue (f : ℕ → ℝ) (p : State) : ℝ :=
  if p.level = 0 then 0 else if p.level % 2 = 1 then f ((p.level - 1) / 2)
  else (f (p.level / 2 - 1) + f (p.level / 2)) / 2

theorem waitingValue_zero (f : ℕ → ℝ) (D : ℤ) : waitingValue f ⟨0, D⟩ = 0 := by
  simp [waitingValue]

theorem waitingValue_odd (f : ℕ → ℝ) (j : ℕ) (D : ℤ) :
    waitingValue f ⟨2 * j + 1, D⟩ = f j := by
  have hzero : 2 * j + 1 ≠ 0 := by omega
  have hodd : (2 * j + 1) % 2 = 1 := by omega
  have hchart : (2 * j + 1 - 1) / 2 = j := by omega
  simp only [waitingValue, hzero, ite_false, hodd, ite_true, hchart]

theorem waitingValue_even (f : ℕ → ℝ) (j : ℕ) (D : ℤ) :
    waitingValue f ⟨2 * j + 2, D⟩ = (f j + f (j + 1)) / 2 := by
  have hzero : 2 * j + 2 ≠ 0 := by omega
  have heven : ¬(2 * j + 2) % 2 = 1 := by omega
  have hdown : (2 * j + 2) / 2 - 1 = j := by omega
  have hup : (2 * j + 2) / 2 = j + 1 := by omega
  simp only [waitingValue, hzero, ite_false, heven, hup, Nat.add_sub_cancel]

theorem waitingValue_level (f : ℕ → ℝ) (p q : State) (h : p.level = q.level) :
    waitingValue f p = waitingValue f q := by
  unfold waitingValue
  rw [h]

/-- The harmonic identity holds for the actual rows during every holding and
at the intervening even-level direction; only the real stopping set is excluded. -/
theorem waitingValue_harmonic (f : ℕ → ℝ) (p : State) (hp : ¬EpochStop p) :
    Binary.avg advance (waitingValue f) p = waitingValue f p := by
  have hp0 : p.level ≠ 0 := fun h => hp (Or.inl h)
  have hpe : ¬integerEpoch p := fun h => hp (Or.inr h)
  by_cases hD : p.offset % 2 = 0
  · have h0 := waitingValue_level f (advance p false) p (Holding.advance_level_even hD false)
    have h1 := waitingValue_level f (advance p true) p (Holding.advance_level_even hD true)
    rw [Binary.avg, h0, h1]
    ring
  · have hs : p.level % 2 = 0 := by
      have hnodd : p.level % 2 ≠ 1 := fun h => hpe ((integerEpoch_iff p).mpr ⟨h, hD⟩)
      have hm := Nat.mod_lt p.level (by decide : 0 < 2)
      omega
    obtain ⟨j, hj⟩ : ∃ j : ℕ, p.level = 2 * j + 2 := ⟨p.level / 2 - 1, by omega⟩
    have hpform : p = ⟨2 * j + 2, p.offset⟩ := by
      cases p
      simp only [State.mk.injEq]
      exact ⟨hj, trivial⟩
    rw [hpform]
    rw [Binary.avg, advance_odd_false _ _ hD,
      show 2 * j + 2 = (2 * j + 1) + 1 by omega, advance_odd_true_succ _ _ hD]
    rw [show 2 * j + 1 + 1 + 1 = 2 * (j + 1) + 1 by omega,
      waitingValue_odd, waitingValue_odd]
    rw [show 2 * j + 1 + 1 = 2 * j + 2 by omega, waitingValue_even]
    ring

theorem waitingValue_abs_le {f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ j, |f j| ≤ B) (p : State) : |waitingValue f p| ≤ B := by
  unfold waitingValue
  split_ifs with hzero hodd
  · simpa only [abs_zero] using hB
  · exact hf _
  · rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    exact (abs_add_le _ _).trans (by linarith [hf (p.level / 2 - 1), hf (p.level / 2)])

/-- A first-return endpoint is observed only at an actual epoch. -/
def endpointValue (f : ℕ → ℝ) (p : State) : ℝ :=
  if p.level = 0 then 0 else if integerEpoch p then f ((p.level - 1) / 2) else 0

def residualValue (f : ℕ → ℝ) (p : State) : ℝ :=
  if EpochStop p then 0 else waitingValue f p

theorem waitingValue_eq_endpoint_add_residual (f : ℕ → ℝ) :
    waitingValue f = fun p => endpointValue f p + residualValue f p := by
  funext p
  by_cases hzero : p.level = 0
  · simp only [waitingValue, endpointValue, residualValue, hzero, ite_true,
      EpochStop, true_or, add_zero]
  · by_cases he : integerEpoch p
    · have hodd : p.level % 2 = 1 := ((integerEpoch_iff p).mp he).1
      simp only [waitingValue, endpointValue, residualValue, hzero, ite_false,
        he, ite_true, hodd, EpochStop, false_or, add_zero]
    · have hstop : ¬EpochStop p := not_or.mpr ⟨hzero, he⟩
      simp only [endpointValue, residualValue, hzero, ite_false, he, hstop, zero_add]

theorem terminal_add (f g : State → ℝ) (H : ℕ) (p : State) :
    Binary.terminal advance EpochStop H (fun q => f q + g q) p =
      Binary.terminal advance EpochStop H f p + Binary.terminal advance EpochStop H g p := by
  induction H generalizing p with
  | zero => rfl
  | succ H ih =>
      by_cases hp : EpochStop p
      · simp only [Binary.terminal, hp, ite_true]
      · simp only [Binary.terminal, hp, ite_false, Binary.avg]
        rw [ih (advance p false), ih (advance p true)]
        ring

theorem terminal_waitingValue (f : ℕ → ℝ) (H : ℕ) (p : State) :
    Binary.terminal advance EpochStop H (waitingValue f) p = waitingValue f p := by
  induction H generalizing p with
  | zero => rfl
  | succ H ih =>
      by_cases hp : EpochStop p
      · simp only [Binary.terminal, hp, ite_true]
      · simp only [Binary.terminal, hp, ite_false, Binary.avg]
        rw [ih (advance p false), ih (advance p true)]
        exact waitingValue_harmonic f p hp

/-- Endpoint reward through `H+1` raw steps, with the initial epoch excluded. -/
def finiteNextEpoch (f : ℕ → ℝ) (H : ℕ) (p : State) : ℝ :=
  Binary.avg advance (Binary.terminal advance EpochStop H (endpointValue f)) p

def nextResidual (f : ℕ → ℝ) (H : ℕ) (p : State) : ℝ :=
  Binary.avg advance (Binary.terminal advance EpochStop H (residualValue f)) p

def nextSurvival (H : ℕ) (p : State) : ℝ :=
  Binary.avg advance (Binary.survival advance EpochStop H) p

/-- Literal chronological path endpoint, frozen at first zero or epoch.
Its terminal test is zero on paths which have not yet reached a real epoch. -/
def stoppedEndpoint (f : ℕ → ℝ) : ℕ → State → Tape → ℝ
  | 0, p, _ => endpointValue f p
  | H + 1, p, Z => if EpochStop p then endpointValue f p else
      stoppedEndpoint f H (advance p (Z 0)) (N04StoppedFreshTape.shift 1 Z)

/-- Positive first return: the initial epoch is left by one actual raw bit. -/
def nextEndpoint (f : ℕ → ℝ) (H : ℕ) (p : State) (Z : Tape) : ℝ :=
  stoppedEndpoint f H (advance p (Z 0)) (N04StoppedFreshTape.shift 1 Z)

theorem endpointValue_abs_le {f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ j, |f j| ≤ B) (p : State) : |endpointValue f p| ≤ B := by
  unfold endpointValue
  split_ifs
  · simpa only [abs_zero] using hB
  · exact hf _
  · simpa only [abs_zero] using hB

theorem stoppedEndpoint_abs_le {f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ j, |f j| ≤ B) (H : ℕ) (p : State) (Z : Tape) :
    |stoppedEndpoint f H p Z| ≤ B := by
  induction H generalizing p Z with
  | zero => exact endpointValue_abs_le hB hf p
  | succ H ih =>
      by_cases hp : EpochStop p
      · simpa only [stoppedEndpoint, hp, ite_true] using endpointValue_abs_le hB hf p
      · simpa only [stoppedEndpoint, hp, ite_false] using
          ih (advance p (Z 0)) (N04StoppedFreshTape.shift 1 Z)

theorem measurable_stoppedEndpoint (f : ℕ → ℝ) (H : ℕ) (p : State) :
    Measurable (stoppedEndpoint f H p) := by
  induction H generalizing p with
  | zero => exact measurable_const
  | succ H ih =>
      by_cases hp : EpochStop p
      · simpa only [stoppedEndpoint, hp, ite_true] using
          (measurable_const : Measurable (fun _ : Tape => endpointValue f p))
      · have heq : stoppedEndpoint f (H + 1) p = fun Z =>
          if Z 0 = true then stoppedEndpoint f H (advance p true)
            (N04StoppedFreshTape.shift 1 Z) else stoppedEndpoint f H (advance p false)
              (N04StoppedFreshTape.shift 1 Z) := by
          funext Z
          cases h : Z 0 <;> simp only [stoppedEndpoint, hp, ite_false, h, ite_true,
            Bool.false_eq_true]
        rw [heq]
        exact Measurable.ite (measurableSet_bitEvent true)
          ((ih (advance p true)).comp (N04StoppedFreshTape.measurable_shift 1))
          ((ih (advance p false)).comp (N04StoppedFreshTape.measurable_shift 1))

/-- Fair splitting applies to state-dependent future observers at the actual
first raw bit. Both half-laws are integrated before the direction is chosen. -/
theorem integral_firstbit_mix (F : Bool → Tape → ℝ) (hF : ∀ b, Measurable (F b))
    {B : ℝ} (hbound : ∀ b Z, |F b Z| ≤ B) :
    (∫ Z, F (Z 0) (N04StoppedFreshTape.shift 1 Z) ∂clockTapeLaw) =
      ((∫ Z, F false Z ∂clockTapeLaw) + (∫ Z, F true Z ∂clockTapeLaw)) / 2 := by
  have hi (b : Bool) : Integrable (fun Z => F b (N04StoppedFreshTape.shift 1 Z))
      clockTapeLaw := by
    apply Integrable.of_bound ((hF b).comp
      (N04StoppedFreshTape.measurable_shift 1)).aestronglyMeasurable B
    exact Eventually.of_forall (fun Z => by
      change ‖F b (N04StoppedFreshTape.shift 1 Z)‖ ≤ B
      simpa only [Real.norm_eq_abs] using hbound b (N04StoppedFreshTape.shift 1 Z))
  have heq : (fun Z => F (Z 0) (N04StoppedFreshTape.shift 1 Z)) = fun Z =>
      (bitEvent false).indicator (fun Y => F false (N04StoppedFreshTape.shift 1 Y)) Z +
        (bitEvent true).indicator (fun Y => F true (N04StoppedFreshTape.shift 1 Y)) Z := by
    funext Z
    cases h : Z 0 <;> simp [bitEvent, h]
  rw [heq, integral_add ((hi false).indicator (measurableSet_bitEvent false))
    ((hi true).indicator (measurableSet_bitEvent true)),
    integral_indicator (measurableSet_bitEvent false),
    integral_indicator (measurableSet_bitEvent true),
    integral_future_on_bit false (hF false).stronglyMeasurable,
    integral_future_on_bit true (hF true).stronglyMeasurable]
  ring

/-- The binary terminal is the expectation of the same actual chronological
stopped endpoint. This identifies the observer, not only its level algebra. -/
theorem integral_stoppedEndpoint {f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ j, |f j| ≤ B) (H : ℕ) (p : State) :
    (∫ Z, stoppedEndpoint f H p Z ∂clockTapeLaw) =
      Binary.terminal advance EpochStop H (endpointValue f) p := by
  induction H generalizing p with
  | zero => simp only [stoppedEndpoint, Binary.terminal, integral_const,
      measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
  | succ H ih =>
      by_cases hp : EpochStop p
      · simp only [stoppedEndpoint, hp, ite_true, Binary.terminal, integral_const,
          measureReal_def, measure_univ, ENNReal.toReal_one, one_smul]
      · simp only [stoppedEndpoint, hp, ite_false]
        rw [integral_firstbit_mix
          (fun b => stoppedEndpoint f H (advance p b))
          (fun b => measurable_stoppedEndpoint f H (advance p b))
          (fun b Z => stoppedEndpoint_abs_le hB hf H (advance p b) Z), ih, ih]
        simp only [Binary.terminal, hp, ite_false, Binary.avg]

/-- Exact tape-law realization of the finite positive next-epoch reward. -/
theorem integral_nextEndpoint {f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ j, |f j| ≤ B) (H : ℕ) (p : State) :
    (∫ Z, nextEndpoint f H p Z ∂clockTapeLaw) = finiteNextEpoch f H p := by
  unfold nextEndpoint
  rw [integral_firstbit_mix
    (fun b => stoppedEndpoint f H (advance p b))
    (fun b => measurable_stoppedEndpoint f H (advance p b))
    (fun b Z => stoppedEndpoint_abs_le hB hf H (advance p b) Z),
    integral_stoppedEndpoint hB hf, integral_stoppedEndpoint hB hf]
  rfl

/-- Exact finite stopped flow; the nonarrival remainder has not been dropped. -/
theorem finite_next_flow (f : ℕ → ℝ) (H : ℕ) (p : State) :
    finiteNextEpoch f H p + nextResidual f H p = Binary.avg advance (waitingValue f) p := by
  have ht (q : State) : Binary.terminal advance EpochStop H (waitingValue f) q =
      Binary.terminal advance EpochStop H (endpointValue f) q +
        Binary.terminal advance EpochStop H (residualValue f) q := by
    rw [waitingValue_eq_endpoint_add_residual, terminal_add]
  have h0 := (ht (advance p false)).symm.trans (terminal_waitingValue f H _)
  have h1 := (ht (advance p true)).symm.trans (terminal_waitingValue f H _)
  unfold finiteNextEpoch nextResidual Binary.avg
  linarith only [h0, h1]

/-- Actual two-direction row in the interior, derived from the raw rows and
the harmonic holding extension, not postulated as a new walk. -/
theorem actual_interior_row (f : ℕ → ℝ) (j : ℕ) (D : ℤ) (hD : D % 2 ≠ 0) :
    Binary.avg advance (waitingValue f) ⟨2 * (j + 1) + 1, D⟩ =
      f j / 4 + f (j + 1) / 2 + f (j + 2) / 4 := by
  have hs : 2 * (j + 1) + 1 = (2 * j + 2) + 1 := by omega
  rw [Binary.avg, advance_odd_false _ _ hD, hs, advance_odd_true_succ _ _ hD]
  rw [show 2 * j + 2 + 1 + 1 = 2 * (j + 1) + 2 by omega,
    waitingValue_even, waitingValue_even]
  ring

/-- At ordinary zero the down direction dies before any coast. The retained
stay/up weights are each one quarter; the missing half is the killed mass. -/
theorem actual_boundary_row (f : ℕ → ℝ) (D : ℤ) (hD : D % 2 ≠ 0) :
    Binary.avg advance (waitingValue f) ⟨1, D⟩ = f 0 / 4 + f 1 / 4 := by
  rw [Binary.avg, advance_odd_false _ _ hD, advance_odd_true_succ 0 D hD,
    show 1 + 1 = 2 * 0 + 2 by omega, waitingValue_even, waitingValue_zero]
  ring

theorem terminal_residual_abs_le {f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ j, |f j| ≤ B) (H : ℕ) (p : State) :
    |Binary.terminal advance EpochStop H (residualValue f) p| ≤
      B * Binary.survival advance EpochStop H p := by
  induction H generalizing p with
  | zero =>
      by_cases hp : EpochStop p
      · simp only [Binary.terminal, residualValue, hp, ite_true, abs_zero,
          Binary.survival, mul_zero, le_refl]
      · simpa only [Binary.terminal, residualValue, hp, ite_false,
          Binary.survival, mul_one] using waitingValue_abs_le hB hf p
  | succ H ih =>
      by_cases hp : EpochStop p
      · simp only [Binary.terminal, residualValue, hp, ite_true, abs_zero,
          Binary.survival, mul_zero, le_refl]
      · simp only [Binary.terminal, Binary.survival, hp, ite_false, Binary.avg]
        rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
        have ha := abs_add_le
          (Binary.terminal advance EpochStop H (residualValue f) (advance p false))
          (Binary.terminal advance EpochStop H (residualValue f) (advance p true))
        linarith only [ha, ih (advance p false), ih (advance p true)]

theorem nextResidual_abs_le {f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ j, |f j| ≤ B) (H : ℕ) (p : State) :
    |nextResidual f H p| ≤ B * nextSurvival H p := by
  unfold nextResidual nextSurvival Binary.avg
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have ha := abs_add_le
    (Binary.terminal advance EpochStop H (residualValue f) (advance p false))
    (Binary.terminal advance EpochStop H (residualValue f) (advance p true))
  linarith only [ha, terminal_residual_abs_le hB hf H (advance p false),
    terminal_residual_abs_le hB hf H (advance p true)]

/-- Canonical absorption is a later stopping event, so its already-proved
vanishing survival pays nonarrival at the next epoch-or-zero stop. -/
theorem epoch_survival_le_absorption (H : ℕ) (p : State) :
    Binary.survival advance EpochStop H p ≤ Binary.survival advance (fun q => q = absorbed) H p := by
  have hnot (q : State) (hq : ¬EpochStop q) : q ≠ absorbed := by
    intro h
    apply hq
    left
    rw [h]
    rfl
  induction H generalizing p with
  | zero =>
      by_cases hp : EpochStop p
      · simpa only [Binary.survival, hp, ite_true] using
          (Binary.survival_nonneg_le_one advance (fun q => q = absorbed) 0 p).1
      · simp only [Binary.survival, hp, hnot p hp, ite_false, le_refl]
  | succ H ih =>
      by_cases hp : EpochStop p
      · simpa only [Binary.survival, hp, ite_true] using
          (Binary.survival_nonneg_le_one advance (fun q => q = absorbed) (H + 1) p).1
      · simp only [Binary.survival, hp, hnot p hp, ite_false]
        exact Binary.avg_mono advance ih p

theorem epoch_survival_tendsto_zero (p : State) :
    Tendsto (fun H => Binary.survival advance EpochStop H p) atTop (𝓝 0) :=
  squeeze_zero (fun H => (Binary.survival_nonneg_le_one advance EpochStop H p).1)
    (fun H => epoch_survival_le_absorption H p) (ShortcutPair.survival_tendsto_zero p)

theorem nextSurvival_tendsto_zero (p : State) :
    Tendsto (fun H => nextSurvival H p) atTop (𝓝 0) := by
  have h := ((epoch_survival_tendsto_zero (advance p false)).add
    (epoch_survival_tendsto_zero (advance p true))).div_const 2
  simpa only [nextSurvival, Binary.avg, add_zero, zero_div] using h

theorem nextResidual_tendsto_zero {f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ j, |f j| ≤ B) (p : State) :
    Tendsto (fun H => nextResidual f H p) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have h : Tendsto (fun H => B * nextSurvival H p) atTop (𝓝 0) := by
    simpa only [mul_zero] using (nextSurvival_tendsto_zero p).const_mul B
  exact squeeze_zero (fun _ => abs_nonneg _) (fun H => nextResidual_abs_le hB hf H p) h

theorem finiteNextEpoch_tendsto_waiting_average {f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ j, |f j| ≤ B) (p : State) :
    Tendsto (fun H => finiteNextEpoch f H p) atTop (𝓝 (Binary.avg advance (waitingValue f) p)) := by
  have h : Tendsto (fun H => Binary.avg advance (waitingValue f) p - nextResidual f H p)
      atTop (𝓝 (Binary.avg advance (waitingValue f) p - 0)) :=
    tendsto_const_nhds.sub (nextResidual_tendsto_zero hB hf p)
  simp only [sub_zero] at h
  apply h.congr'
  exact Eventually.of_forall (fun H => by linarith only [finite_next_flow f H p])

theorem actual_interior_first_return_limit {f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ j, |f j| ≤ B) (j : ℕ) (D : ℤ) (hD : D % 2 ≠ 0) :
    Tendsto (fun H => finiteNextEpoch f H ⟨2 * (j + 1) + 1, D⟩) atTop
      (𝓝 (f j / 4 + f (j + 1) / 2 + f (j + 2) / 4)) := by
  simpa only [actual_interior_row f j D hD] using
    finiteNextEpoch_tendsto_waiting_average hB hf ⟨2 * (j + 1) + 1, D⟩

theorem actual_boundary_first_return_limit {f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ j, |f j| ≤ B) (D : ℤ) (hD : D % 2 ≠ 0) :
    Tendsto (fun H => finiteNextEpoch f H ⟨1, D⟩) atTop (𝓝 (f 0 / 4 + f 1 / 4)) := by
  simpa only [actual_boundary_row f D hD] using
    finiteNextEpoch_tendsto_waiting_average hB hf ⟨1, D⟩

theorem actual_tape_interior_first_return_limit {f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ j, |f j| ≤ B) (j : ℕ) (D : ℤ) (hD : D % 2 ≠ 0) :
    Tendsto (fun H => ∫ Z, nextEndpoint f H ⟨2 * (j + 1) + 1, D⟩ Z ∂clockTapeLaw)
      atTop (𝓝 (f j / 4 + f (j + 1) / 2 + f (j + 2) / 4)) := by
  simpa only [integral_nextEndpoint hB hf] using
    actual_interior_first_return_limit hB hf j D hD

theorem actual_tape_boundary_first_return_limit {f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ j, |f j| ≤ B) (D : ℤ) (hD : D % 2 ≠ 0) :
    Tendsto (fun H => ∫ Z, nextEndpoint f H ⟨1, D⟩ Z ∂clockTapeLaw)
      atTop (𝓝 (f 0 / 4 + f 1 / 4)) := by
  simpa only [integral_nextEndpoint hB hf] using
    actual_boundary_first_return_limit hB hf D hD

end
end Collatz.N04EpochTransition
