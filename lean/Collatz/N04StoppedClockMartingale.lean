import Collatz.N04StoppedHoldingMoments
import Collatz.N04MartingaleMaximal

/-!
# The actual odd-holding clock with a paid terminal holding

The driver is the existing chronological fair tape. A level-zero departure
uses `advance`, including its swap. Later level-zero arrivals freeze before
coasts. The process stops after at most `m` odd landings, completing the last
odd holding. The remaining mean is two at an odd-level even-offset state,
and zero elsewhere. Its compensated clock is harmonic for the actual rows.

The quadratic harmonic identity supplies a linear second moment `2m`,
independently of the raw horizon. No offset mixing or independence of
successive offsets is assumed. Even-holding bias and the final relative
physical-clock estimate remain separate consumers.
-/

namespace Collatz.N04StoppedClockMartingale

noncomputable section

open Set MeasureTheory Filter ProbabilityTheory Function
open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04OddHolding
open Collatz.N04ClockControl Collatz.N04ClockMartingale Collatz.N04EpochClockControl
open Collatz.N04StoppedHoldingMoments Collatz.N04StoppedFreshTape Collatz.N04FreshTape
open Collatz.N04ExcursionProcess Collatz.N04EpochExtraction Collatz.N04StoppedStateLaw
open scoped BigOperators NNReal ENNReal
open scoped Classical

def oddHold (p : State) : ℕ := if p.level % 2 = 1 ∧ p.offset % 2 = 0 then 1 else 0
def oddLanding (p : State) : ℕ := if p.level % 2 = 0 ∧ p.offset % 2 ≠ 0 then 1 else 0
def oddRemaining (p : State) : ℝ := 2 * (oddHold p : ℝ)

theorem oddHold_add_oddLanding_le_one (p : State) : oddHold p + oddLanding p ≤ 1 := by
  unfold oddHold oddLanding
  split_ifs <;> omega

theorem oddRemaining_nonneg (p : State) : 0 ≤ oddRemaining p := by
  unfold oddRemaining
  positivity

theorem levelParity_iff (p : State) :
    parityP (p.level : Z2) = true ↔ p.level % 2 = 1 := by
  rw [← Int.cast_natCast, parityP_intCast]
  simp only [parityZ, decide_eq_true_eq]
  omega

theorem oddRemaining_even_level (p : State) (hs : p.level % 2 = 0) : oddRemaining p = 0 := by
  simp [oddRemaining, oddHold, hs]

theorem oddRemaining_odd_offset (p : State) (hD : parityP (p.offset : Z2) = true) :
    oddRemaining p = 0 := by
  have hd : p.offset % 2 ≠ 0 := by
    rw [parityP_intCast] at hD
    simp only [parityZ, decide_eq_true_eq] at hD
    omega
  simp [oddRemaining, oddHold, hd]

theorem oddRemaining_odd_even (p : State) (hs : parityP (p.level : Z2) = true)
    (hD : parityP (p.offset : Z2) = false) : oddRemaining p = 2 := by
  have hd : p.offset % 2 = 0 := by
    rw [parityP_intCast] at hD
    by_contra hn
    have hodd := parityZ_eq_true hn
    rw [hD] at hodd
    cases hodd
  simp [oddRemaining, oddHold, (levelParity_iff p).mp hs, hd]

theorem balanced_remaining (p q : State)
    (hs0 : parityP (p.level : Z2) = true) (hs1 : parityP (q.level : Z2) = true)
    (hD : (parityP (p.offset : Z2) = false ∧ parityP (q.offset : Z2) = true) ∨
      (parityP (p.offset : Z2) = true ∧ parityP (q.offset : Z2) = false)) :
    (oddRemaining p + oddRemaining q) / 2 = 1 ∧
      (oddRemaining p ^ 2 + oddRemaining q ^ 2) / 2 = 2 := by
  rcases hD with ⟨h0, h1⟩ | ⟨h0, h1⟩
  · rw [oddRemaining_odd_even p hs0 h0, oddRemaining_odd_offset q h1]
    norm_num
  · rw [oddRemaining_odd_offset p h0, oddRemaining_odd_even q hs1 h1]
    norm_num

/-- Literal child remaining-mean moments, including the departure swap. -/
theorem oddRemaining_children (p : State) :
    (oddRemaining (advance p false) + oddRemaining (advance p true)) / 2 =
        (oddHold p + oddLanding p : ℕ) ∧
      (oddRemaining (advance p false) ^ 2 + oddRemaining (advance p true) ^ 2) / 2 =
        2 * (oddHold p + oddLanding p : ℕ) := by
  by_cases hd : p.offset % 2 = 0
  · have hl0 : (advance p false).level = p.level := by
      rcases p with ⟨s, D⟩
      simp_all [advance]
    have hl1 : (advance p true).level = p.level := by
      rcases p with ⟨s, D⟩
      simp_all [advance]
    by_cases hs : p.level % 2 = 1
    · have hp : 0 < p.level := by omega
      have hsP := (levelParity_iff p).mpr hs
      have hdP : parityP (p.offset : Z2) = false := by
        rw [parityP_intCast]
        exact parityZ_eq_false hd
      have h0 := rawStep_rawEmbed p false hp
      have h1 := rawStep_rawEmbed p true hp
      simp only [rawStep, Bool.false_eq_true, ite_false, ite_true] at h0 h1
      have hsplit := odd_level_children_split (p.level : Z2) (p.offset : Z2) hsP hdP
      change (parityP (raw0 (rawEmbed p)).2 = false ∧ parityP (raw1 (rawEmbed p)).2 = true) ∨
        (parityP (raw0 (rawEmbed p)).2 = true ∧ parityP (raw1 (rawEmbed p)).2 = false) at hsplit
      rw [h0, h1] at hsplit
      have hb := balanced_remaining (advance p false) (advance p true)
        (by rwa [hl0]) (by rwa [hl1]) hsplit
      simpa [oddHold, oddLanding, hs, hd] using hb
    · have hseven : p.level % 2 = 0 := by omega
      rw [oddRemaining_even_level _ (by rwa [hl0]),
        oddRemaining_even_level _ (by rwa [hl1])]
      simp [oddHold, oddLanding, hs, hd]
  · by_cases hs : p.level % 2 = 0
    · obtain ⟨_, _, hs0, hs1, hsplit⟩ := actual_odd_landing_structure p hs hd
      have hb := balanced_remaining (advance p false) (advance p true) hs0 hs1 hsplit
      simpa [oddHold, oddLanding, hs, hd] using hb
    · have hp : 0 < p.level := by omega
      have hodd : p.level % 2 = 1 := by omega
      have hl0 : (advance p false).level = p.level + 1 := by
        rcases p with ⟨s, D⟩
        simp_all [advance]
      have hl1 : (advance p true).level = p.level - 1 := by
        rcases p with ⟨s, D⟩
        change 0 < s at hp
        cases s <;> simp_all [advance]
      rw [oddRemaining_even_level _ (by rw [hl0]; omega),
        oddRemaining_even_level _ (by rw [hl1]; omega)]
      simp [oddHold, oddLanding, hd, hodd]

structure OddClockState where
  state : State
  holdings : ℕ
  landings : ℕ
  departure : Bool

def oddClockDone (m : ℕ) (c : OddClockState) : Prop :=
  (c.departure = false ∧ c.state.level = 0) ∨
    (m ≤ c.landings ∧ oddRemaining c.state = 0)

/-- Direction cap completes the final odd holding; boundary arrivals freeze
before coasts. The first departure is a separately allowed canonical step. -/
def oddClockStep (m : ℕ) (c : OddClockState) (b : Bool) : OddClockState :=
  if oddClockDone m c then c else
    ⟨advance c.state b, c.holdings + oddHold c.state,
      c.landings + oddLanding c.state, false⟩

def oddClockValue (c : OddClockState) : ℝ :=
  (c.holdings : ℝ) - (c.landings : ℝ) + oddRemaining c.state

def oddClockQuadratic (c : OddClockState) : ℝ :=
  oddClockValue c ^ 2 - 2 * (c.landings : ℝ) + oddRemaining c.state

theorem oddClockValue_harmonic (m : ℕ) (c : OddClockState) :
    Binary.avg (oddClockStep m) oddClockValue c = oddClockValue c := by
  by_cases hdone : oddClockDone m c
  · simp only [Binary.avg, oddClockStep, hdone, ite_true]
    ring
  · have hp := (oddRemaining_children c.state).1
    unfold Binary.avg oddClockStep oddClockValue
    simp only [hdone, ite_false, Nat.cast_add]
    unfold oddRemaining at *
    push_cast at hp
    linarith

theorem oddClockQuadratic_harmonic (m : ℕ) (c : OddClockState) :
    Binary.avg (oddClockStep m) oddClockQuadratic c = oddClockQuadratic c := by
  by_cases hdone : oddClockDone m c
  · simp only [Binary.avg, oddClockStep, hdone, ite_true]
    ring
  · obtain ⟨hp, hq⟩ := oddRemaining_children c.state
    have h01 := oddHold_add_oddLanding_le_one c.state
    have hsquare : ((oddHold c.state + oddLanding c.state : ℕ) : ℝ) ^ 2 =
        (oddHold c.state + oddLanding c.state : ℕ) := by
      interval_cases h : oddHold c.state + oddLanding c.state <;> norm_num
    unfold Binary.avg oddClockStep oddClockQuadratic oddClockValue
    simp only [hdone, ite_false, Nat.cast_add]
    unfold oddRemaining at *
    push_cast at hp hq hsquare
    linear_combination
      (2 * ((c.holdings : ℝ) - (c.landings : ℝ)) -
        2 * ((oddLanding c.state : ℝ) - (oddHold c.state : ℝ)) + 1) * hp + hq - hsquare

theorem expect_harmonic {S : Type*} (step : S → Bool → S) (f : S → ℝ)
    (hf : ∀ p, Binary.avg step f p = f p) (n : ℕ) (p : S) :
    Binary.expect step n f p = f p := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih => simp only [Binary.expect_succ, Binary.avg, ih]; exact hf p

theorem oddClockStep_landings_le (m : ℕ) (c : OddClockState) (hc : c.landings ≤ m) (b : Bool) :
    (oddClockStep m c b).landings ≤ m := by
  by_cases hdone : oddClockDone m c
  · simp [oddClockStep, hdone, hc]
  · have h01 := oddHold_add_oddLanding_le_one c.state
    have hbound : c.landings + oddLanding c.state ≤ m := by
      by_cases hlt : c.landings < m
      · omega
      · have heq : c.landings = m := by omega
        have hR : oddRemaining c.state ≠ 0 := by
          intro h
          exact hdone (Or.inr ⟨by omega, h⟩)
        have hpos : oddHold c.state ≠ 0 := by
          intro h
          exact hR (by simp [oddRemaining, h])
        omega
    simpa only [oddClockStep, hdone, ite_false] using hbound

theorem expect_oddClock_landings_le (m n : ℕ) (c : OddClockState) (hc : c.landings ≤ m) :
    Binary.expect (oddClockStep m) n (fun c => (c.landings : ℝ)) c ≤ m := by
  induction n generalizing c with
  | zero => change (c.landings : ℝ) ≤ (m : ℝ); exact_mod_cast hc
  | succ n ih =>
    have h0 := ih _ (oddClockStep_landings_le m c hc false)
    have h1 := ih _ (oddClockStep_landings_le m c hc true)
    simp only [Binary.expect_succ, Binary.avg]
    linarith

def oddClockInitial (d : ℤ) : OddClockState := ⟨⟨0, d⟩, 0, 0, true⟩
def oddClock (m : ℕ) (d : ℤ) (n : ℕ) (Z : Tape) : ℝ :=
  oddClockValue (driverRun (oddClockStep m) n (oddClockInitial d) Z)

theorem oddClockStep_terminal (m : ℕ) (c : OddClockState) (hc : oddClockDone m c) (b : Bool) :
    oddClockStep m c b = c := by simp only [oddClockStep, hc, ite_true]

theorem oddClock_terminal_freeze (m n : ℕ) (c : OddClockState)
    (hc : oddClockDone m c) (Z : Tape) : driverRun (oddClockStep m) n c Z = c := by
  induction n generalizing Z with
  | zero => rfl
  | succ n ih =>
    rw [driverRun, oddClockStep_terminal m c hc]
    exact ih (shift 1 Z)

/-- At completed odd holdings the compensated value is exactly the source
centered odd-holding count. Unfinished holdings retain their payment. -/
theorem oddClock_completed_holding_value (c : OddClockState)
    (hc : oddRemaining c.state = 0) :
    oddClockValue c = (c.holdings : ℝ) - (c.landings : ℝ) := by
  rw [oddClockValue, hc, add_zero]

theorem oddClock_landings_le (m : ℕ) (d : ℤ) (n : ℕ) (Z : Tape) :
    (driverRun (oddClockStep m) n (oddClockInitial d) Z).landings ≤ m := by
  have h (n : ℕ) (c : OddClockState) (hc : c.landings ≤ m) (Z : Tape) :
      (driverRun (oddClockStep m) n c Z).landings ≤ m := by
    induction n generalizing c Z with
    | zero => exact hc
    | succ n ih =>
      rw [driverRun]
      exact ih _ (oddClockStep_landings_le m c hc (Z 0)) (shift 1 Z)
  exact h n (oddClockInitial d) (by simp [oddClockInitial]) Z

theorem oddClock_initial (m : ℕ) (d : ℤ) (Z : Tape) : oddClock m d 0 Z = 0 := by
  simp [oddClock, driverRun, oddClockInitial, oddClockValue, oddRemaining, oddHold]

theorem binary_expect_sub {S : Type*} (step : S → Bool → S) (n : ℕ) (f g : S → ℝ) (p : S) :
    Binary.expect step n (fun p => f p - g p) p =
      Binary.expect step n f p - Binary.expect step n g p := by
  have h := Binary.expect_add step f (fun p => -1 * g p) n p
  rw [Binary.expect_smul] at h
  simpa only [neg_one_mul, sub_eq_add_neg] using h

/-- Exact variance identity for the literal odd clock. The terminal
remaining mean is retained and has the helpful negative sign. -/
theorem oddClock_second_moment_identity (m : ℕ) (d : ℤ) (n : ℕ) :
    (∫ Z, oddClock m d n Z ^ 2 ∂clockTapeLaw) =
      2 * Binary.expect (oddClockStep m) n (fun c => (c.landings : ℝ)) (oddClockInitial d) -
        Binary.expect (oddClockStep m) n (fun c => oddRemaining c.state) (oddClockInitial d) := by
  have h := expect_harmonic (oddClockStep m) oddClockQuadratic
    (oddClockQuadratic_harmonic m) n (oddClockInitial d)
  have hsplit : oddClockQuadratic = fun c =>
      (oddClockValue c ^ 2 - 2 * (c.landings : ℝ)) + oddRemaining c.state := rfl
  have hzero : oddClockQuadratic (oddClockInitial d) = 0 := by
    simp [oddClockQuadratic, oddClockInitial, oddClockValue, oddRemaining, oddHold]
  rw [hzero] at h
  rw [hsplit, Binary.expect_add, binary_expect_sub, Binary.expect_smul] at h
  have hi := integral_driverRun (oddClockStep m) n (oddClockInitial d)
    (fun c => oddClockValue c ^ 2)
  change (∫ Z, oddClock m d n Z ^ 2 ∂clockTapeLaw) = _ at hi
  rw [hi]
  linarith

/-- The second moment is linear in the odd-landing cap and uniform in the
raw horizon and signed departure offset. No variance premise is imported. -/
theorem oddClock_second_moment_le (m : ℕ) (d : ℤ) (n : ℕ) :
    (∫ Z, oddClock m d n Z ^ 2 ∂clockTapeLaw) ≤ 2 * (m : ℝ) := by
  rw [oddClock_second_moment_identity]
  have hU := expect_oddClock_landings_le m n (oddClockInitial d) (by simp [oddClockInitial])
  have hR := Binary.expect_nonneg (oddClockStep m) (fun c => oddRemaining_nonneg c.state)
    n (oddClockInitial d)
  linarith

/-- The natural exposed-bit filtration is exactly the finite prefix sigma
algebra. This identifies its events rather than assuming a past adapter. -/
theorem clockFiltration_eq_prefix (n : ℕ) :
    clockFiltration n = MeasurableSpace.comap (tapePrefix n) inferInstance := by
  apply le_antisymm
  · change tapeSigma {i | i < n} ≤ _
    apply iSup₂_le
    intro i hi
    change i < n at hi
    let m := MeasurableSpace.comap (tapePrefix n) (inferInstance : MeasurableSpace (Fin n → Bool))
    have hpre : @Measurable Tape (Fin n → Bool) m _ (tapePrefix n) :=
      measurable_iff_comap_le.mpr le_rfl
    have heval := (measurable_pi_apply (⟨i, hi⟩ : Fin n)).comp hpre
    exact heval.comap_le
  · have hp : @Measurable Tape (Fin n → Bool) (clockFiltration n) _ (tapePrefix n) := by
      let : MeasurableSpace Tape := clockFiltration n
      apply measurable_pi_iff.mpr
      intro i
      exact measurable_tapeEval i.isLt
    exact hp.comap_le

theorem driverReward_stronglyAdapted {S : Type*} (step : S → Bool → S) (p : S) (f : S → ℝ) :
    StronglyAdapted clockFiltration (fun n Z => f (driverRun step n p Z)) := by
  intro n
  change @StronglyMeasurable Tape ℝ _ (clockFiltration n)
    (fun Z => f (driverRun step n p Z))
  rw [clockFiltration_eq_prefix, driverRun_prefix_representation]
  have hp : @Measurable Tape (Fin n → Bool)
      (MeasurableSpace.comap (tapePrefix n) inferInstance) _ (tapePrefix n) :=
    measurable_iff_comap_le.mpr le_rfl
  exact ((measurable_of_finite _).comp hp).stronglyMeasurable

/-- Actual one-step conditional reward law on every event of the exposed
prefix, retaining the observed state. Finite prefix values give integrability. -/
theorem integral_driver_succ_on_prefix {S : Type*} (step : S → Bool → S)
    (n : ℕ) (p : S) (f : S → ℝ) (C : Set (Fin n → Bool)) (hC : MeasurableSet C) :
    (∫ Z in prefixEvent n C, f (driverRun step (n + 1) p Z) ∂clockTapeLaw) =
      ∫ Z in prefixEvent n C, Binary.avg step f (driverRun step n p Z) ∂clockTapeLaw := by
  let P := Fin n → Bool
  let g : P → S := fun w => driverRun step n p (extendPrefix n w)
  let μ : Measure P := cutStateLaw n C (id : P → P)
  let F : P × Tape → ℝ := fun w => f (step (g w.1) (w.2 0))
  let : IsFiniteMeasure μ := (clockTapeLaw.restrict (prefixEvent n C)).isFiniteMeasure_map _
  have hF : Measurable F := measurable_from_prod_countable_right (fun w =>
    (measurable_of_finite (fun b : Bool => f (step (g w) b))).comp (measurable_pi_apply 0))
  let B : ℝ := ∑ a : P × Bool, |f (step (g a.1) a.2)|
  have hb (w : P) (b : Bool) : |f (step (g w) b)| ≤ B :=
    Finset.single_le_sum (f := fun a : P × Bool => |f (step (g a.1) a.2)|)
      (fun _ _ => abs_nonneg _) (Finset.mem_univ (w, b))
  have hi : Integrable F (μ.prod clockTapeLaw) := by
    apply Integrable.of_bound hF.aestronglyMeasurable B
    exact Eventually.of_forall (fun w => by simpa only [Real.norm_eq_abs] using hb w.1 (w.2 0))
  have hstate (Z : Tape) : g (tapePrefix n Z) = driverRun step n p Z := by
    apply driverRun_prefix
    intro i hi
    simp only [extendPrefix, dite_eq_left hi, tapePrefix]
  have hj : Measurable (fun Z : Tape => (prefixState n (id : P → P) Z, shift n Z)) :=
    (measurable_prefixState n id).prodMk (measurable_shift n)
  calc
    _ = ∫ Z, F (prefixState n (id : P → P) Z, shift n Z)
        ∂clockTapeLaw.restrict (prefixEvent n C) := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun Z => by
        simp only [F, prefixState, id_eq, hstate, shift, Nat.add_zero, driverRun_succ_end])
    _ = ∫ w, F w ∂cutJointLaw n C (id : P → P) :=
      (integral_map_of_stronglyMeasurable hj hF.stronglyMeasurable).symm
    _ = ∫ w, F w ∂μ.prod clockTapeLaw := by rw [cutJointLaw_eq_prod n C hC id]
    _ = ∫ w, (∫ Z, F (w, Z) ∂clockTapeLaw) ∂μ := integral_prod F hi
    _ = ∫ w, Binary.avg step f (g w) ∂μ := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun w => integral_driverRun step 1 (g w) f)
    _ = ∫ Z in prefixEvent n C, Binary.avg step f (driverRun step n p Z) ∂clockTapeLaw := by
      have hf : StronglyMeasurable (fun w : P => Binary.avg step f (g w)) :=
        (measurable_of_finite _).stronglyMeasurable
      dsimp only [μ]
      rw [cutStateLaw, integral_map_of_stronglyMeasurable
        (measurable_prefixState n id) hf]
      apply integral_congr_ae
      exact Eventually.of_forall (fun Z => by simp only [prefixState, id_eq, hstate])

/-- A harmonic reward of the literal fair driver is a martingale for its
actual natural past. No martingale or conditional-mean premise is imported. -/
theorem driver_harmonic_martingale {S : Type*} (step : S → Bool → S) (p : S) (f : S → ℝ)
    (hf : ∀ q, Binary.avg step f q = f q) :
    Martingale (fun n Z => f (driverRun step n p Z)) clockFiltration clockTapeLaw := by
  apply martingale_of_setIntegral_eq_succ (driverReward_stronglyAdapted step p f)
    (fun n => integrable_driverReward step n p f)
  intro n A hA
  rw [clockFiltration_eq_prefix, MeasurableSpace.measurableSet_comap] at hA
  obtain ⟨C, hC, rfl⟩ := hA
  have h := integral_driver_succ_on_prefix step n p f C hC
  simp only [hf] at h
  exact h.symm

theorem oddClock_martingale (m : ℕ) (d : ℤ) :
    Martingale (oddClock m d) clockFiltration clockTapeLaw :=
  driver_harmonic_martingale (oddClockStep m) (oddClockInitial d) oddClockValue
    (oddClockValue_harmonic m)

/-- Exact actual centered increment identity in the natural chronological
filtration. The next raw bit is averaged before any direction is selected. -/
theorem oddClock_conditional_increment (m : ℕ) (d : ℤ) (n : ℕ) :
    clockTapeLaw[(fun Z => oddClock m d (n + 1) Z - oddClock m d n Z) |
      clockFiltration n] =ᵐ[clockTapeLaw] (fun _ => (0 : ℝ)) := by
  have hX := oddClock_martingale m d
  have hs := condExp_sub (hX.integrable (n + 1)) (hX.integrable n) (clockFiltration n)
  have hnext := hX.condExp_ae_eq (Nat.le_succ n)
  have hcur := condExp_of_stronglyMeasurable (clockFiltration.le n) (hX.1 n) (hX.integrable n)
  rw [hcur] at hs
  filter_upwards [hs, hnext] with Z hZ heq
  change clockTapeLaw[oddClock m d (n + 1) - oddClock m d n | clockFiltration n] Z = 0
  rw [hZ]
  simp only [Pi.sub_apply, heq, sub_self]

theorem oddClock_integrable_square (m : ℕ) (d : ℤ) (n : ℕ) :
    Integrable (fun Z => oddClock m d n Z ^ 2) clockTapeLaw :=
  integrable_driverReward (oddClockStep m) n (oddClockInitial d) (fun c => oddClockValue c ^ 2)

theorem oddClock_square_submartingale (m : ℕ) (d : ℤ) :
    Submartingale (fun n Z => ‖oddClock m d n Z‖ ^ 2) clockFiltration clockTapeLaw := by
  have hX := oddClock_martingale m d
  have hi (n : ℕ) : Integrable (fun Z => ‖oddClock m d n Z‖ ^ 2) clockTapeLaw := by
    simpa only [Real.norm_eq_abs, sq_abs] using oddClock_integrable_square m d n
  refine ⟨fun n => (hX.1 n).norm.pow 2, ?_, hi⟩
  intro i j hij
  have hint : Integrable (fun Z => ‖oddClock m d j Z‖ ^ (2 : ℝ)) clockTapeLaw := by
    simpa only [Real.rpow_two] using hi j
  have h := Integrable.norm_condExp_rpow_le (m := clockFiltration i)
    (f := oddClock m d j) (by norm_num : (1 : ℝ) ≤ 2) hint
  filter_upwards [h, hX.condExp_ae_eq hij] with Z hZ heq
  simpa only [Real.rpow_two, heq] using hZ

/-- Actual finite raw-time maximal estimate with a landing-linear numerator.
The event includes the unfinished holding through its remaining-mean payment.
The numerator stays `2m` as the raw horizon grows. -/
theorem oddClock_squared_maximal (m : ℕ) (d : ℤ) (ε : ℝ≥0) (N : ℕ) :
    (ε ^ 2) * clockTapeLaw {Z | ∃ n ≤ N, (ε : ℝ) ≤ |oddClock m d n Z|} ≤
      ENNReal.ofReal (2 * (m : ℝ)) := by
  have hsub := oddClock_square_submartingale m d
  have hmax := maximal_ineq hsub (fun n Z => sq_nonneg _) (ε := ε ^ 2) N
  have heq : {Z | ((ε ^ 2 : ℝ≥0) : ℝ) ≤
      (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun n => ‖oddClock m d n Z‖ ^ 2)} =
      {Z | ∃ n ≤ N, (ε : ℝ) ≤ |oddClock m d n Z|} := by
    ext Z
    simp only [Set.mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_range,
      Nat.lt_succ_iff, NNReal.coe_pow, Real.norm_eq_abs]
    constructor
    · rintro ⟨n, hn, hε⟩
      exact ⟨n, hn, (sq_le_sq₀ ε.property (abs_nonneg _)).mp hε⟩
    · rintro ⟨n, hn, hε⟩
      exact ⟨n, hn, (sq_le_sq₀ ε.property (abs_nonneg _)).mpr hε⟩
  rw [heq] at hmax
  have hi : Integrable (fun Z => ‖oddClock m d N Z‖ ^ 2) clockTapeLaw := by
    simpa only [Real.norm_eq_abs, sq_abs] using oddClock_integrable_square m d N
  have hle := (setIntegral_le_integral
    (s := {Z | ∃ n ≤ N, (ε : ℝ) ≤ |oddClock m d n Z|})
    hi (Eventually.of_forall (fun Z => sq_nonneg _))).trans
    (by simpa only [Real.norm_eq_abs, sq_abs] using oddClock_second_moment_le m d N)
  exact hmax.trans (ENNReal.ofReal_le_ofReal hle)

/-- The raw horizon can be removed with the same landing-linear bound.
This covers any completed holding selected by its actual random raw time. -/
theorem oddClock_squared_maximal_all_raw (m : ℕ) (d : ℤ) (ε : ℝ≥0) :
    (ε ^ 2) * clockTapeLaw {Z | ∃ n, (ε : ℝ) ≤ |oddClock m d n Z|} ≤
      ENNReal.ofReal (2 * (m : ℝ)) := by
  let A (N : ℕ) : Set Tape := {Z | ∃ n ≤ N, (ε : ℝ) ≤ |oddClock m d n Z|}
  have hm : Monotone A := by
    intro N M hNM Z hZ
    obtain ⟨n, hn, hε⟩ := hZ
    exact ⟨n, hn.trans hNM, hε⟩
  have heq : {Z | ∃ n, (ε : ℝ) ≤ |oddClock m d n Z|} = ⋃ N, A N := by
    ext Z
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A]
    constructor
    · rintro ⟨n, hε⟩
      exact ⟨n, n, le_rfl, hε⟩
    · rintro ⟨N, n, _, hε⟩
      exact ⟨n, hε⟩
  rw [heq, hm.measure_iUnion, ENNReal.mul_iSup]
  apply iSup_le
  intro N
  exact oddClock_squared_maximal m d ε N

end
end Collatz.N04StoppedClockMartingale
