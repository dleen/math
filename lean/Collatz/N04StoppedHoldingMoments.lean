import Collatz.N04EpochClockControl
import Collatz.N04EpochExtraction
import Collatz.N04EpochRestartLaw

/-!
# Actual holding moments at prefix-selected pre-direction cuts

The horizontal count is driven by successive bits of the actual IID tape.
It stops at an odd offset or level zero. The pre-direction observer takes
one canonical `advance` step before counting holding on the untouched suffix.
Nonarrival is retained by the existing defective stopped state law.

No epoch martingale, clock law of large numbers, or independence of departure
states is assumed. The concluding moment identities concern the actual cut
law and may have mass below one.
-/

namespace Collatz.N04StoppedHoldingMoments

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter Function
open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04ClockControl
open Collatz.N04ClockMartingale Collatz.N04StoppedFreshTape Collatz.N04ExcursionProcess
open Collatz.N04EpochExtraction Collatz.N04HoldingSecondMoment Collatz.N04EpochClockControl
open Collatz.N04StoppedStateLaw Collatz.N04EpochRestartLaw
open scoped BigOperators ENNReal
open scoped Classical

local instance stoppedHoldingMeasurableState : MeasurableSpace State := ⊤
local instance stoppedHoldingCountableState : Countable State :=
  Function.Injective.countable (f := fun p : State => (p.level, p.offset)) (by
    intro p q h
    rcases p with ⟨s, D⟩
    rcases q with ⟨t, E⟩
    simp only [Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    rfl)

/-- Chronological fair driver recursion, reusable for the augmented count. -/
def driverRun {S : Type*} (step : S → Bool → S) : ℕ → S → Tape → S
  | 0, p, _ => p
  | n + 1, p, Z => driverRun step n (step p (Z 0)) (shift 1 Z)

theorem driverRun_prefix {S : Type*} (step : S → Bool → S) (n : ℕ)
    (p : S) (Z Z' : Tape) (hZ : ∀ i < n, Z i = Z' i) :
    driverRun step n p Z = driverRun step n p Z' := by
  induction n generalizing p Z Z' with
  | zero => rfl
  | succ n ih =>
    have h0 := hZ 0 (by omega)
    simp only [driverRun, h0]
    apply ih
    intro i hi
    exact hZ (1 + i) (by omega)

theorem driverRun_prefix_representation {S : Type*} (step : S → Bool → S)
    (n : ℕ) (p : S) (f : S → ℝ) :
    (fun Z => f (driverRun step n p Z)) =
      (fun w : Fin n → Bool => f (driverRun step n p (extendPrefix n w))) ∘ tapePrefix n := by
  funext Z
  congr 1
  apply driverRun_prefix
  intro i hi
  simp only [extendPrefix, dite_eq_left hi, tapePrefix]

theorem measurable_driverReward {S : Type*} (step : S → Bool → S)
    (n : ℕ) (p : S) (f : S → ℝ) :
    Measurable (fun Z => f (driverRun step n p Z)) := by
  rw [driverRun_prefix_representation]
  exact (measurable_of_finite _).comp (measurable_prefix n)

theorem integrable_driverReward {S : Type*} (step : S → Bool → S)
    (n : ℕ) (p : S) (f : S → ℝ) :
    Integrable (fun Z => f (driverRun step n p Z)) clockTapeLaw := by
  let g : (Fin n → Bool) → ℝ := fun w => f (driverRun step n p (extendPrefix n w))
  let μ := Measure.map (tapePrefix n) clockTapeLaw
  let : IsFiniteMeasure μ := clockTapeLaw.isFiniteMeasure_map (tapePrefix n)
  have hg : Integrable g μ := Integrable.of_finite
  rw [driverRun_prefix_representation]
  exact hg.comp_aemeasurable (measurable_prefix n).aemeasurable

/-- Exact chronological tape expectation, with no global boundedness premise
on the terminal reward; every finite prefix has finitely many values. -/
theorem integral_driverRun {S : Type*} (step : S → Bool → S) (n : ℕ) (p : S)
    (f : S → ℝ) :
    (∫ Z, f (driverRun step n p Z) ∂clockTapeLaw) = Binary.expect step n f p := by
  induction n generalizing p with
  | zero => simp [driverRun]
  | succ n ih =>
    let F (b : Bool) : Tape → ℝ := fun Z => f (driverRun step n (step p b) Z)
    have hFm (b : Bool) : Measurable (F b) := measurable_driverReward step n (step p b) f
    have hFi (b : Bool) : Integrable (fun Z => F b (shift 1 Z)) clockTapeLaw := by
      have hi : Integrable (F b) (Measure.map (shift 1) clockTapeLaw) := by
        have heq : Measure.map (shift 1) clockTapeLaw = clockTapeLaw := by
          simpa only [tapeLaw, clockTapeLaw] using iid_shift_law fairBitLaw 1
        rw [heq]
        exact integrable_driverReward step n (step p b) f
      exact hi.comp_aemeasurable (measurable_shift 1).aemeasurable
    have heq : (fun Z => f (driverRun step (n + 1) p Z)) = fun Z =>
        (bitEvent false).indicator (fun Y => F false (shift 1 Y)) Z +
        (bitEvent true).indicator (fun Y => F true (shift 1 Y)) Z := by
      funext Z
      cases h : Z 0 <;> simp [driverRun, bitEvent, h, F]
    rw [heq, integral_add ((hFi false).indicator (measurableSet_bitEvent false))
      ((hFi true).indicator (measurableSet_bitEvent true)),
      integral_indicator (measurableSet_bitEvent false),
      integral_indicator (measurableSet_bitEvent true),
      integral_future_on_bit false (hFm false).stronglyMeasurable,
      integral_future_on_bit true (hFm true).stronglyMeasurable]
    change (∫ Z, f (driverRun step n (step p false) Z) ∂clockTapeLaw) / 2 +
      (∫ Z, f (driverRun step n (step p true) Z) ∂clockTapeLaw) / 2 = _
    rw [ih, ih, Binary.expect_succ, Binary.avg]
    ring

/-- The canonical positive holding count, including signed offsets.
Boundary absorption has zero holding and is frozen before any coast. -/
def integerHoldingStep (pa : State × ℝ) (b : Bool) : State × ℝ :=
  if pa.1.level = 0 ∨ pa.1.offset % 2 ≠ 0 then pa
    else (advance pa.1 b, pa.2 + 1)

def horizontalCount (n : ℕ) (p : State) (Z : Tape) : ℝ :=
  (driverRun integerHoldingStep n (p, 0) Z).2

theorem driverRun_succ_end {S : Type*} (step : S → Bool → S) (n : ℕ) (p : S) (Z : Tape) :
    driverRun step (n + 1) p Z = step (driverRun step n p Z) (Z n) := by
  induction n generalizing p Z with
  | zero => rfl
  | succ n ih =>
    rw [driverRun, ih, driverRun]
    simp only [shift, Nat.add_comm 1 n]

/-- Before the holding exit the observer uses exactly the chronological
canonical excursion states and has counted precisely the elapsed raw steps. -/
theorem horizontalCount_before_exit (n : ℕ) (p : State) (Z : Tape)
    (hhold : ∀ i < n, 0 < (excursionState i p Z).level ∧
      (excursionState i p Z).offset % 2 = 0) :
    driverRun integerHoldingStep n (p, 0) Z = (excursionState n p Z, (n : ℝ)) := by
  induction n with
  | zero => simp [driverRun, excursionState]
  | succ n ih =>
    have hi := ih (fun i hi => hhold i (by omega))
    have hn := hhold n (by omega)
    rw [driverRun_succ_end, hi, excursionState_succ_end]
    simp [integerHoldingStep, Nat.ne_of_gt hn.1, hn.2, excursionStep]

theorem integerHoldingStep_stopped (n : ℕ) (p : State) (a : ℝ)
    (hp : p.level = 0 ∨ p.offset % 2 ≠ 0) (Z : Tape) :
    driverRun integerHoldingStep n (p, a) Z = (p, a) := by
  induction n generalizing Z with
  | zero => rfl
  | succ n ih =>
    simp only [driverRun, integerHoldingStep, hp, ite_true]
    exact ih (shift 1 Z)

/-- During horizontal holding the compact observer and actual integer
observer agree for every tape; positive level stays fixed until the stop. -/
theorem driverRun_holding_raw_agreement (n : ℕ) (p : State) (a : ℝ)
    (hp : 0 < p.level) (Z : Tape) :
    driverRun countedHoldingStep n (rawEmbed p, a) Z =
      (rawEmbed (driverRun integerHoldingStep n (p, a) Z).1,
        (driverRun integerHoldingStep n (p, a) Z).2) := by
  induction n generalizing p a Z with
  | zero => rfl
  | succ n ih =>
    by_cases hd : p.offset % 2 = 0
    · have hp0 : p.level ≠ 0 := Nat.ne_of_gt hp
      have hpar : parityP (p.offset : Z2) = false := by
        rw [parityP_intCast]
        exact parityZ_eq_false hd
      have hlevel : (advance p (Z 0)).level = p.level := by
        rcases p with ⟨s, D⟩
        cases Z 0 <;> simp_all [advance]
      have hraw := rawStep_rawEmbed p (Z 0) hp
      have hc : countedHoldingStep (rawEmbed p, a) (Z 0) =
          (rawStep (Z 0) (rawEmbed p), a + 1) := by
        simp [countedHoldingStep, rawEmbed, hpar]
      have hi : integerHoldingStep (p, a) (Z 0) = (advance p (Z 0), a + 1) := by
        simp [integerHoldingStep, hp0, hd]
      rw [driverRun, driverRun, hc, hi, hraw]
      exact ih (advance p (Z 0)) (a + 1) (by rwa [hlevel]) (shift 1 Z)
    · have hpar : parityP (p.offset : Z2) = true := by
        rw [parityP_intCast]
        exact parityZ_eq_true hd
      have hc : countedHoldingStep (rawEmbed p, a) (Z 0) = (rawEmbed p, a) := by
        simp [countedHoldingStep, rawEmbed, hpar]
      have hi : integerHoldingStep (p, a) (Z 0) = (p, a) := by
        simp [integerHoldingStep, hd]
      rw [driverRun, driverRun, hc, hi]
      exact ih p a hp (shift 1 Z)

theorem horizontalCount_moments (n : ℕ) (p : State) :
    (∫ Z, horizontalCount n p Z ∂clockTapeLaw) = positiveHoldingMean n p ∧
      (∫ Z, (horizontalCount n p Z) ^ 2 ∂clockTapeLaw) = positiveHoldingSecond n p := by
  by_cases hp : p.level = 0
  · have heq : horizontalCount n p = fun _ => 0 := by
      funext Z
      exact congrArg Prod.snd (integerHoldingStep_stopped n p 0 (Or.inl hp) Z)
    simp [heq, positiveHoldingMean, positiveHoldingSecond, hp]
  · have hagree : ∀ Z, horizontalCount n p Z =
        (driverRun countedHoldingStep n (rawEmbed p, 0) Z).2 := by
      intro Z
      exact (congrArg Prod.snd (driverRun_holding_raw_agreement n p 0 (by omega) Z)).symm
    have h1 := integral_driverRun countedHoldingStep n (rawEmbed p, (0 : ℝ)) Prod.snd
    have h2 := integral_driverRun countedHoldingStep n (rawEmbed p, (0 : ℝ))
      (fun za => za.2 ^ 2)
    rw [countedHolding_expect_first] at h1
    rw [countedHolding_expect_second] at h2
    constructor
    · simpa only [hagree, zero_add, positiveHoldingMean, hp, ite_false] using h1
    · simpa only [hagree, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, zero_add,
        positiveHoldingSecond, hp, ite_false] using h2

theorem horizontalCount_nonneg (n : ℕ) (p : State) (Z : Tape) :
    0 ≤ horizontalCount n p Z := by
  have h (n : ℕ) (p : State) (a : ℝ) (ha : 0 ≤ a) (Z : Tape) :
      0 ≤ (driverRun integerHoldingStep n (p, a) Z).2 := by
    induction n generalizing p a Z with
    | zero => exact ha
    | succ n ih =>
      rw [driverRun]
      dsimp only [integerHoldingStep]
      split_ifs
      · exact ih p a ha (shift 1 Z)
      · exact ih _ (a + 1) (by linarith) (shift 1 Z)
  exact h n p 0 (by norm_num) Z

theorem horizontalCount_mono (p : State) (Z : Tape) : Monotone (fun n => horizontalCount n p Z) := by
  have h (n : ℕ) (p : State) (a : ℝ) (Z : Tape) :
      (driverRun integerHoldingStep n (p, a) Z).2 ≤
        (driverRun integerHoldingStep (n + 1) (p, a) Z).2 := by
    induction n generalizing p a Z with
    | zero =>
      simp only [driverRun, integerHoldingStep]
      split_ifs <;> dsimp <;> linarith
    | succ n ih =>
      rw [driverRun, driverRun]
      exact ih _ _ (shift 1 Z)
  exact monotone_nat_of_le_succ (fun n => h n p 0 Z)

theorem measurable_horizontalCount (n : ℕ) :
    Measurable (fun w : State × Tape => horizontalCount n w.1 w.2) :=
  measurable_from_prod_countable_right (fun p =>
    measurable_driverReward integerHoldingStep n (p, 0) Prod.snd)

def fullHorizontalCount (p : State) (Z : Tape) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal (horizontalCount n p Z)

def fullHorizontalSquare (p : State) (Z : Tape) : ℝ≥0∞ :=
  ⨆ n : ℕ, ENNReal.ofReal ((horizontalCount n p Z) ^ 2)

/-- The monotone square observer is literally the square of the full count,
also on the event of an infinite holding interval. -/
theorem fullHorizontalSquare_eq_sq (p : State) (Z : Tape) :
    fullHorizontalSquare p Z = fullHorizontalCount p Z ^ 2 := by
  have hm : Monotone (fun n => ENNReal.ofReal (horizontalCount n p Z)) :=
    fun i j hij => ENNReal.ofReal_le_ofReal (horizontalCount_mono p Z hij)
  have hms : Monotone (fun n => ENNReal.ofReal ((horizontalCount n p Z) ^ 2)) :=
    fun i j hij => ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (horizontalCount_nonneg i p Z) (horizontalCount_mono p Z hij) 2)
  have h : Tendsto (fun n => ENNReal.ofReal ((horizontalCount n p Z) ^ 2)) atTop
      (nhds (fullHorizontalCount p Z ^ 2)) := by
    have ht := ((ENNReal.continuous_pow 2).tendsto _).comp (tendsto_atTop_iSup hm)
    have heq : (fun n : ℕ => ENNReal.ofReal (horizontalCount n p Z ^ 2)) =
        (fun n : ℕ => ENNReal.ofReal (horizontalCount n p Z) ^ 2) := by
      funext n
      exact ENNReal.ofReal_pow (horizontalCount_nonneg n p Z) 2
    rw [heq]
    exact ht
  exact iSup_eq_of_tendsto hms h

theorem measurable_fullHorizontalCount :
    Measurable (fun w : State × Tape => fullHorizontalCount w.1 w.2) :=
  Measurable.iSup (fun n => (measurable_horizontalCount n).ennreal_ofReal)

theorem measurable_fullHorizontalSquare :
    Measurable (fun w : State × Tape => fullHorizontalSquare w.1 w.2) :=
  Measurable.iSup (fun n => ((measurable_horizontalCount n).pow_const 2).ennreal_ofReal)

/-- Unbounded moment identities by monotone raw horizons; no tail premise. -/
theorem fullHorizontal_moments (p : State) :
    (∫⁻ Z, fullHorizontalCount p Z ∂clockTapeLaw) = fullPositiveHoldingMean p ∧
      (∫⁻ Z, fullHorizontalSquare p Z ∂clockTapeLaw) = fullPositiveHoldingSecond p := by
  have hm (n : ℕ) : Measurable (horizontalCount n p) :=
    measurable_driverReward integerHoldingStep n (p, 0) Prod.snd
  have h1 (n : ℕ) : (∫⁻ Z, ENNReal.ofReal (horizontalCount n p Z) ∂clockTapeLaw) =
      ENNReal.ofReal (positiveHoldingMean n p) := by
    have heq := ofReal_integral_eq_lintegral_ofReal
      (integrable_driverReward integerHoldingStep n (p, 0) Prod.snd)
      (Eventually.of_forall (horizontalCount_nonneg n p))
    change ENNReal.ofReal (∫ Z, horizontalCount n p Z ∂clockTapeLaw) = _ at heq
    rw [(horizontalCount_moments n p).1] at heq
    exact heq.symm
  have h2 (n : ℕ) : (∫⁻ Z, ENNReal.ofReal ((horizontalCount n p Z) ^ 2) ∂clockTapeLaw) =
      ENNReal.ofReal (positiveHoldingSecond n p) := by
    have heq := ofReal_integral_eq_lintegral_ofReal
      (integrable_driverReward integerHoldingStep n (p, 0) (fun za => za.2 ^ 2))
      (Eventually.of_forall (fun Z => sq_nonneg (horizontalCount n p Z)))
    change ENNReal.ofReal (∫ Z, horizontalCount n p Z ^ 2 ∂clockTapeLaw) = _ at heq
    rw [(horizontalCount_moments n p).2] at heq
    exact heq.symm
  have hmono1 : Monotone (fun n Z => ENNReal.ofReal (horizontalCount n p Z)) :=
    fun i j hij Z => ENNReal.ofReal_le_ofReal (horizontalCount_mono p Z hij)
  have hmono2 : Monotone (fun n Z => ENNReal.ofReal ((horizontalCount n p Z) ^ 2)) :=
    fun i j hij Z => ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ (horizontalCount_nonneg i p Z) (horizontalCount_mono p Z hij) 2)
  constructor
  · simp only [fullHorizontalCount]
    rw [lintegral_iSup (fun n => (hm n).ennreal_ofReal) hmono1]
    simp only [h1]
    by_cases hp : p.level = 0
    · simp [positiveHoldingMean, fullPositiveHoldingMean, hp]
    · simp only [positiveHoldingMean, fullPositiveHoldingMean, hp, ite_false]
      rfl
  · simp only [fullHorizontalSquare]
    rw [lintegral_iSup (fun n => ((hm n).pow_const 2).ennreal_ofReal) hmono2]
    simp only [h2]
    by_cases hp : p.level = 0
    · simp [positiveHoldingSecond, fullPositiveHoldingSecond, hp]
    · simp only [positiveHoldingSecond, fullPositiveHoldingSecond, hp, ite_false]
      rfl

/-- One fair canonical direction precedes the holding; the next bit is the
first horizontal bit, including at zero-level departure. -/
def landingCount (n : ℕ) (p : State) (Z : Tape) : ℝ :=
  horizontalCount n (advance p (Z 0)) (shift 1 Z)

theorem measurable_landingCount (n : ℕ) :
    Measurable (fun w : State × Tape => landingCount n w.1 w.2) := by
  apply measurable_from_prod_countable_right
  intro p
  have h0 := (measurable_driverReward integerHoldingStep n (advance p false, 0) Prod.snd).comp
    (measurable_shift 1)
  have h1 := (measurable_driverReward integerHoldingStep n (advance p true, 0) Prod.snd).comp
    (measurable_shift 1)
  have heq : landingCount n p = fun Z => if Z 0 = true then
      horizontalCount n (advance p true) (shift 1 Z) else
      horizontalCount n (advance p false) (shift 1 Z) := by
    funext Z
    cases h : Z 0 <;> simp [landingCount, h]
  change Measurable (landingCount n p)
  rw [heq]
  exact Measurable.ite (measurableSet_bitEvent true) h1 h0

def fullLandingCount (p : State) (Z : Tape) : ℝ≥0∞ :=
  fullHorizontalCount (advance p (Z 0)) (shift 1 Z)

def fullLandingSquare (p : State) (Z : Tape) : ℝ≥0∞ :=
  fullHorizontalSquare (advance p (Z 0)) (shift 1 Z)

theorem fullLandingSquare_eq_sq (p : State) (Z : Tape) :
    fullLandingSquare p Z = fullLandingCount p Z ^ 2 :=
  fullHorizontalSquare_eq_sq _ _

theorem measurable_fullLandingCount :
    Measurable (fun w : State × Tape => fullLandingCount w.1 w.2) := by
  change Measurable (fun w : State × Tape => ⨆ n, ENNReal.ofReal (landingCount n w.1 w.2))
  exact Measurable.iSup (fun n => (measurable_landingCount n).ennreal_ofReal)

theorem measurable_fullLandingSquare :
    Measurable (fun w : State × Tape => fullLandingSquare w.1 w.2) := by
  change Measurable (fun w : State × Tape => ⨆ n, ENNReal.ofReal ((landingCount n w.1 w.2) ^ 2))
  exact Measurable.iSup (fun n => ((measurable_landingCount n).pow_const 2).ennreal_ofReal)

/-- A nonnegative state-dependent reward is averaged over the first driver
bit, with the future law retaining its original mass. -/
theorem lintegral_fair_landing (F : State × Tape → ℝ≥0∞) (hF : Measurable F) (p : State) :
    (∫⁻ Z, F (advance p (Z 0), shift 1 Z) ∂clockTapeLaw) =
      (2 : ℝ≥0∞)⁻¹ * ((∫⁻ Z, F (advance p false, Z) ∂clockTapeLaw) +
        (∫⁻ Z, F (advance p true, Z) ∂clockTapeLaw)) := by
  have hm (b : Bool) : Measurable (fun Z => F (advance p b, Z)) :=
    hF.comp (measurable_const.prodMk measurable_id)
  have heq : (fun Z => F (advance p (Z 0), shift 1 Z)) = fun Z =>
      (bitEvent false).indicator (fun Y => F (advance p false, shift 1 Y)) Z +
        (bitEvent true).indicator (fun Y => F (advance p true, shift 1 Y)) Z := by
    funext Z
    cases h : Z 0 <;> simp [bitEvent, h]
  have hfalse : Measurable (fun Z : Tape =>
      (bitEvent false).indicator (fun Y => F (advance p false, shift 1 Y)) Z) :=
    ((hm false).comp (measurable_shift 1)).indicator (measurableSet_bitEvent false)
  rw [heq, lintegral_add_left hfalse]
  rw [lintegral_indicator (measurableSet_bitEvent false),
    lintegral_indicator (measurableSet_bitEvent true)]
  have hbit (b : Bool) : (∫⁻ Z in bitEvent b, F (advance p b, shift 1 Z) ∂clockTapeLaw) =
      (2 : ℝ≥0∞)⁻¹ * ∫⁻ Z, F (advance p b, Z) ∂clockTapeLaw := by
    rw [← lintegral_map (hm b) (measurable_shift 1), map_shift_restrict_bit,
      lintegral_smul_measure, smul_eq_mul]
  rw [hbit false, hbit true, mul_add]

theorem fullLanding_moments (p : State) :
    (∫⁻ Z, fullLandingCount p Z ∂clockTapeLaw) = fullOddLandingMean p ∧
      (∫⁻ Z, fullLandingSquare p Z ∂clockTapeLaw) = fullOddLandingSecond p := by
  constructor
  · simp only [fullLandingCount]
    rw [lintegral_fair_landing _ measurable_fullHorizontalCount]
    rw [(fullHorizontal_moments (advance p false)).1, (fullHorizontal_moments (advance p true)).1]
    rfl
  · simp only [fullLandingSquare]
    rw [lintegral_fair_landing _ measurable_fullHorizontalSquare]
    rw [(fullHorizontal_moments (advance p false)).2, (fullHorizontal_moments (advance p true)).2]
    rfl

/-- Actual pre-direction prefix cut first/second moments. This law may be
defective: no probability or almost-sure arrival premise is inserted. -/
theorem stopped_pre_direction_moments
    (C : (n : ℕ) → Set (Fin n → Bool)) (g : (n : ℕ) → (Fin n → Bool) → State)
    (hC : ∀ n, MeasurableSet (C n)) :
    (∫⁻ w, fullLandingCount w.1 w.2 ∂stoppedJointLaw C g) =
        (∫⁻ p, fullOddLandingMean p ∂stoppedStateLaw C g) ∧
      (∫⁻ w, fullLandingSquare w.1 w.2 ∂stoppedJointLaw C g) =
        (∫⁻ p, fullOddLandingSecond p ∂stoppedStateLaw C g) := by
  constructor
  · rw [lintegral_stoppedJointLaw C g hC _ measurable_fullLandingCount]
    apply lintegral_congr
    intro p
    exact (fullLanding_moments p).1
  · rw [lintegral_stoppedJointLaw C g hC _ measurable_fullLandingSquare]
    apply lintegral_congr
    intro p
    exact (fullLanding_moments p).2

/-- Source odd-landing moments retain the cut's actual arrival mass. -/
theorem stopped_odd_landing_moments
    (C : (n : ℕ) → Set (Fin n → Bool)) (g : (n : ℕ) → (Fin n → Bool) → State)
    (hC : ∀ n, MeasurableSet (C n))
    (hentry : ∀ᵐ p ∂stoppedStateLaw C g, p.level % 2 = 0 ∧ p.offset % 2 ≠ 0) :
    (∫⁻ w, fullLandingCount w.1 w.2 ∂stoppedJointLaw C g) = stoppedStateLaw C g univ ∧
      (∫⁻ w, fullLandingSquare w.1 w.2 ∂stoppedJointLaw C g) = 3 * stoppedStateLaw C g univ := by
  obtain ⟨h1, h2⟩ := stopped_pre_direction_moments C g hC
  constructor
  · rw [h1]
    have heq : fullOddLandingMean =ᵐ[stoppedStateLaw C g] fun _ => 1 :=
      hentry.mono (fun p hp => (actual_odd_landing_full_moments p hp.1 hp.2).1)
    rw [lintegral_congr_ae heq, lintegral_const, one_mul]
  · rw [h2]
    have heq : fullOddLandingSecond =ᵐ[stoppedStateLaw C g] fun _ => 3 :=
      hentry.mono (fun p hp => (actual_odd_landing_full_moments p hp.1 hp.2).2)
    rw [lintegral_congr_ae heq, lintegral_const]

/-- The actual chronological odd-level epoch cuts restart with the complete
state-dependent even-landing first and second holding moments. -/
theorem epoch_pre_direction_moments (p : State) (m : ℕ) :
    (∫⁻ w, fullLandingCount w.1 w.2 ∂epochStateFutureLaw p m) =
        (∫⁻ q, fullOddLandingMean q ∂epochStateLaw p m) ∧
      (∫⁻ w, fullLandingSquare w.1 w.2 ∂epochStateFutureLaw p m) =
        (∫⁻ q, fullOddLandingSecond q ∂epochStateLaw p m) :=
  stopped_pre_direction_moments _ _ (measurableSet_epochCutCylinder p m)

/-- Arbitrary additional information in the exposed pre-direction prefix
retains the same state-dependent moment law at an actual chronological epoch.
This is the event-tested conditional-law form, not just a pooled average. -/
theorem epoch_pre_direction_moments_on_past (p : State) (m : ℕ)
    (B : (n : ℕ) → Set (Fin n → Bool)) (hB : ∀ n, MeasurableSet (B n)) :
    (∫⁻ w, fullLandingCount w.1 w.2
        ∂stoppedJointLaw (fun n => epochCutCylinder p m n ∩ B n) (statePrefix p)) =
        (∫⁻ q, fullOddLandingMean q
          ∂stoppedStateLaw (fun n => epochCutCylinder p m n ∩ B n) (statePrefix p)) ∧
      (∫⁻ w, fullLandingSquare w.1 w.2
        ∂stoppedJointLaw (fun n => epochCutCylinder p m n ∩ B n) (statePrefix p)) =
        (∫⁻ q, fullOddLandingSecond q
          ∂stoppedStateLaw (fun n => epochCutCylinder p m n ∩ B n) (statePrefix p)) :=
  stopped_pre_direction_moments _ _ (fun n => (measurableSet_epochCutCylinder p m n).inter (hB n))

theorem terminal_down_landing_count_zero (n : ℕ) (D : ℤ) (hD : D % 2 ≠ 0)
    (Z : Tape) : horizontalCount n (advance ⟨1, D⟩ true) Z = 0 := by
  have hlevel : (advance ⟨1, D⟩ true).level = 0 := by simp [advance_odd_true_succ 0 D hD]
  exact congrArg Prod.snd (integerHoldingStep_stopped n _ 0 (Or.inl hlevel) Z)

/-- Actual positive even-level pre-direction section. Frozen boundary
states are excluded; zero-level departure remains a separate first step. -/
def evenPreDirection (p : State) : Prop :=
  0 < p.level ∧ p.level % 2 = 0 ∧ p.offset % 2 ≠ 0

def firstEvenCut (p : State) (n : ℕ) : Set Tape :=
  {Z | evenPreDirection (excursionState n p Z) ∧
    ∀ i < n, ¬evenPreDirection (excursionState i p Z)}

theorem firstEvenCut_prefix (p : State) (n : ℕ) (Z Z' : Tape)
    (hZ : ∀ i < n, Z i = Z' i) : Z ∈ firstEvenCut p n ↔ Z' ∈ firstEvenCut p n := by
  have hn := excursionState_prefix n p Z Z' hZ
  have hi (i : ℕ) (hin : i < n) := excursionState_prefix i p Z Z'
    (fun j hj => hZ j (hj.trans hin))
  simp only [firstEvenCut, Set.mem_ofPred_eq, hn]
  constructor <;> rintro ⟨hcur, hpast⟩
  · refine ⟨hcur, fun i hin => ?_⟩
    rw [← hi i hin]
    exact hpast i hin
  · refine ⟨hcur, fun i hin => ?_⟩
    rw [hi i hin]
    exact hpast i hin

def firstEvenCylinder (p : State) (n : ℕ) : Set (Fin n → Bool) :=
  {w | extendPrefix n w ∈ firstEvenCut p n}

theorem measurableSet_firstEvenCylinder (p : State) (n : ℕ) :
    MeasurableSet (firstEvenCylinder p n) := (Set.toFinite _).measurableSet

theorem firstEvenCut_eq_prefixEvent (p : State) (n : ℕ) :
    firstEvenCut p n = prefixEvent n (firstEvenCylinder p n) := by
  ext Z
  change (Z ∈ firstEvenCut p n) ↔ extendPrefix n (tapePrefix n Z) ∈ firstEvenCut p n
  apply firstEvenCut_prefix
  intro i hi
  simp only [extendPrefix, dite_eq_left hi, tapePrefix]

theorem firstEvenCut_pairwise_disjoint (p : State) : Pairwise (Disjoint on firstEvenCut p) := by
  intro n m hnm
  apply Set.disjoint_left.mpr
  intro Z hn hm
  rcases lt_or_gt_of_ne hnm with hlt | hgt
  · exact hm.2 n hlt hn.1
  · exact hn.2 m hgt hm.1

theorem firstEvenStateLaw_entry (p : State) :
    ∀ᵐ q ∂stoppedStateLaw (firstEvenCylinder p) (statePrefix p),
      q.level % 2 = 0 ∧ q.offset % 2 ≠ 0 := by
  unfold stoppedStateLaw
  apply Measure.ae_sum_iff.mpr
  intro n
  unfold cutStateLaw
  apply (ae_map_iff
    (μ := clockTapeLaw.restrict (prefixEvent n (firstEvenCylinder p n)))
    (measurable_prefixState n (statePrefix p n)).aemeasurable
    (show MeasurableSet {q : State | q.level % 2 = 0 ∧ q.offset % 2 ≠ 0} from trivial)).mpr
  have hm := self_mem_ae_restrict (μ := clockTapeLaw)
    (measurableSet_prefixEvent n (firstEvenCylinder p n)
    (measurableSet_firstEvenCylinder p n))
  filter_upwards [hm] with Z hZ
  have hC : extendPrefix n (tapePrefix n Z) ∈ firstEvenCut p n := hZ
  exact hC.1.2

/-- A fully instantiated chronological entry cut: the first even-level
direction, if reached. Odd-landing moments equal one and three times its
actual arrival mass, with no conditioning on future excursion survival. -/
theorem first_even_pre_direction_moments (p : State) :
    (∫⁻ w, fullLandingCount w.1 w.2
      ∂stoppedJointLaw (firstEvenCylinder p) (statePrefix p)) =
        clockTapeLaw (⋃ n, firstEvenCut p n) ∧
      (∫⁻ w, fullLandingSquare w.1 w.2
      ∂stoppedJointLaw (firstEvenCylinder p) (statePrefix p)) =
        3 * clockTapeLaw (⋃ n, firstEvenCut p n) := by
  have h := stopped_odd_landing_moments (firstEvenCylinder p) (statePrefix p)
    (measurableSet_firstEvenCylinder p) (firstEvenStateLaw_entry p)
  have hd : Pairwise (Disjoint on fun n => prefixEvent n (firstEvenCylinder p n)) := by
    simpa only [← firstEvenCut_eq_prefixEvent] using firstEvenCut_pairwise_disjoint p
  rw [stoppedStateLaw_mass _ _ (measurableSet_firstEvenCylinder p) hd] at h
  simpa only [← firstEvenCut_eq_prefixEvent] using h

end
end Collatz.N04StoppedHoldingMoments
