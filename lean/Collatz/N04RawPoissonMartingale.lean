import Collatz.N04SmallWalkBudget
import Collatz.N04StoppedClockMartingale

/-!
# A bounded Poisson corrector along the literal capped raw excursion

The fair raw increment of a bounded state potential is centered directly.
Its variance is paid by the actual raw-clock budget, with a cap imposed on
directions before future bits are read. This supplies a reusable clock
payment for the epoch resolvent; identifying that resolvent's drift with
the capped Cesaro bias remains a separate theorem.
-/

namespace Collatz.N04RawPoissonMartingale

noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open Collatz.ShortcutPair Collatz.N04ClockMartingale
open Collatz.N04StoppedFreshTape Collatz.N04StoppedHoldingMoments
open Collatz.N04StoppedClockMartingale Collatz.N04SmallWalkBudget
open Collatz.N04DirectionExtraction Collatz.N04ExcursionProcess
open scoped BigOperators NNReal ENNReal Classical

structure PoissonState where
  state : State
  remaining : ℕ
  value : ℝ
  steps : ℝ

def poissonDone (c : PoissonState) : Prop := c.state.level = 0 ∨ c.remaining = 0

def poissonIncrement (h : State → ℝ) (p : State) (b : Bool) : ℝ :=
  h (advance p b) - Binary.avg advance h p

def poissonStep (h : State → ℝ) (c : PoissonState) (b : Bool) : PoissonState :=
  if poissonDone c then c else
    ⟨advance c.state b, c.remaining - directionIndicator c.state,
      c.value + poissonIncrement h c.state b, c.steps + 1⟩

def poissonInitial (L : ℕ) (p : State) : PoissonState := ⟨p, L, 0, 0⟩

def poissonClock (h : State → ℝ) (L : ℕ) (p : State) (n : ℕ) (W : Tape) : ℝ :=
  (driverRun (poissonStep h) n (poissonInitial L p) W).value

theorem poissonIncrement_sum (h : State → ℝ) (p : State) :
    poissonIncrement h p false + poissonIncrement h p true = 0 := by
  unfold poissonIncrement Binary.avg
  ring

theorem poissonIncrement_abs_le {h : State → ℝ} {B : ℝ}
    (hh : ∀ p, |h p| ≤ B) (p : State) (b : Bool) :
    |poissonIncrement h p b| ≤ 2 * B := by
  have ha : |Binary.avg advance h p| ≤ B := by
    have h0 := abs_le.mp (hh (advance p false))
    have h1 := abs_le.mp (hh (advance p true))
    rw [abs_le, Binary.avg]
    constructor <;> linarith
  have ht := abs_sub_le (h (advance p b)) 0 (Binary.avg advance h p)
  simp only [sub_zero, zero_sub, abs_neg] at ht
  exact (ht.trans (add_le_add (hh _) ha)).trans_eq (by ring)

theorem poissonValue_harmonic (h : State → ℝ) (c : PoissonState) :
    Binary.avg (poissonStep h) PoissonState.value c = c.value := by
  by_cases hc : poissonDone c
  · simp only [Binary.avg, poissonStep, hc, ite_true]
    ring
  · have hi := poissonIncrement_sum h c.state
    simp only [Binary.avg, poissonStep, hc, ite_false]
    linarith

theorem poissonClock_martingale (h : State → ℝ) (L : ℕ) (p : State) :
    Martingale (poissonClock h L p) clockFiltration clockTapeLaw :=
  driver_harmonic_martingale (poissonStep h) (poissonInitial L p)
    PoissonState.value (poissonValue_harmonic h)

def poissonQuadratic (B : ℝ) (c : PoissonState) : ℝ :=
  c.value ^ 2 - 4 * B ^ 2 * c.steps

theorem poissonQuadratic_superharmonic {h : State → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hh : ∀ p, |h p| ≤ B) (c : PoissonState) :
    Binary.avg (poissonStep h) (poissonQuadratic B) c ≤ poissonQuadratic B c := by
  by_cases hc : poissonDone c
  · simp only [Binary.avg, poissonStep, hc, ite_true]
    linarith
  · have hi := poissonIncrement_sum h c.state
    have hx : 2 * c.value * (poissonIncrement h c.state false +
        poissonIncrement h c.state true) = 0 := by rw [hi]; ring
    have h0 := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2 * B)).mpr
      (poissonIncrement_abs_le hh c.state false)
    have h1 := (sq_le_sq₀ (abs_nonneg _) (by positivity : 0 ≤ 2 * B)).mpr
      (poissonIncrement_abs_le hh c.state true)
    simp only [sq_abs] at h0 h1
    simp only [Binary.avg, poissonStep, hc, ite_false, poissonQuadratic]
    nlinarith [hx]

theorem expect_superharmonic {S : Type*} (step : S → Bool → S) (f : S → ℝ)
    (hf : ∀ c, Binary.avg step f c ≤ f c) (n : ℕ) (c : S) :
    Binary.expect step n f c ≤ f c := by
  induction n generalizing c with
  | zero => exact le_rfl
  | succ n ih =>
    exact (Binary.avg_mono step (fun q => ih q) c).trans (hf c)

theorem poissonRun_terminal (h : State → ℝ) (n : ℕ) (c : PoissonState)
    (hc : poissonDone c) (W : Tape) : driverRun (poissonStep h) n c W = c := by
  induction n generalizing W with
  | zero => rfl
  | succ n ih =>
    rw [driverRun, poissonStep, ite_eq_left hc]
    exact ih (shift 1 W)

theorem cappedClock_terminal (n L : ℕ) (p : State) (W : Tape)
    (hp : p.level = 0 ∨ L = 0) : cappedClock n L p W = 0 := by
  cases n <;> simp only [cappedClock, hp, ite_true]

theorem poissonRun_steps (h : State → ℝ) (n : ℕ) (c : PoissonState) (W : Tape) :
    (driverRun (poissonStep h) n c W).steps =
      c.steps + cappedClock n c.remaining c.state W := by
  induction n generalizing c W with
  | zero => simp only [driverRun, cappedClock, add_zero]
  | succ n ih =>
    by_cases hc : poissonDone c
    · rw [poissonRun_terminal h (n + 1) c hc W,
        cappedClock_terminal (n + 1) c.remaining c.state W hc, add_zero]
    · have hp : c.state.level ≠ 0 := by intro hp; exact hc (Or.inl hp)
      have hr : c.remaining ≠ 0 := by intro hr; exact hc (Or.inr hr)
      simp only [driverRun, poissonStep, hc, ite_false, ih, cappedClock, hp, hr,
        or_self, ite_false, excursionStep]
      ring

theorem poissonClock_second_moment_le {h : State → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hh : ∀ p, |h p| ≤ B) (L : ℕ) (p : State) (n : ℕ) :
    (∫ W, poissonClock h L p n W ^ 2 ∂clockTapeLaw) ≤
      4 * B ^ 2 * (payment p + 20 * walkBudget L p.level) := by
  have hs := expect_superharmonic (poissonStep h) (poissonQuadratic B)
    (poissonQuadratic_superharmonic hB hh) n (poissonInitial L p)
  have hzero : poissonQuadratic B (poissonInitial L p) = 0 := by
    simp [poissonQuadratic, poissonInitial]
  rw [hzero] at hs
  have hsplit : poissonQuadratic B = fun c => c.value ^ 2 - (4 * B ^ 2) * c.steps := rfl
  rw [hsplit, binary_expect_sub, Binary.expect_smul] at hs
  have hsq := integral_driverRun (poissonStep h) n (poissonInitial L p)
    (fun c => c.value ^ 2)
  have ht := integral_driverRun (poissonStep h) n (poissonInitial L p) PoissonState.steps
  have heq : (fun W => (driverRun (poissonStep h) n (poissonInitial L p) W).steps) =
      cappedClock n L p := by
    funext W
    rw [poissonRun_steps]
    simp only [poissonInitial, zero_add]
  rw [heq] at ht
  change (∫ W, poissonClock h L p n W ^ 2 ∂clockTapeLaw) = _ at hsq
  rw [hsq]
  have hb := mul_le_mul_of_nonneg_left (integral_cappedClock_le n L p)
    (by positivity : 0 ≤ 4 * B ^ 2)
  rw [ht] at hb
  linarith

def cappedPoissonSum (h : State → ℝ) : ℕ → ℕ → State → Tape → ℝ
  | 0, _, _, _ => 0
  | n + 1, L, p, W => if p.level = 0 ∨ L = 0 then 0 else
      h p - Binary.avg advance h p +
        cappedPoissonSum h n (L - directionIndicator p) (advance p (W 0)) (shift 1 W)

theorem cappedPoissonSum_terminal (h : State → ℝ) (n L : ℕ) (p : State) (W : Tape)
    (hp : p.level = 0 ∨ L = 0) : cappedPoissonSum h n L p W = 0 := by
  cases n <;> simp only [cappedPoissonSum, hp, ite_true]

theorem poissonRun_telescope (h : State → ℝ) (n : ℕ) (c : PoissonState) (W : Tape) :
    (driverRun (poissonStep h) n c W).value = c.value +
      cappedPoissonSum h n c.remaining c.state W +
      h (driverRun (poissonStep h) n c W).state - h c.state := by
  induction n generalizing c W with
  | zero => simp [driverRun, cappedPoissonSum]
  | succ n ih =>
    by_cases hc : poissonDone c
    · rw [poissonRun_terminal h (n + 1) c hc W,
        cappedPoissonSum_terminal h (n + 1) c.remaining c.state W hc]
      ring
    · simp only [driverRun, poissonStep, hc, ite_false]
      rw [ih]
      have hp : ¬(c.state.level = 0 ∨ c.remaining = 0) := hc
      simp only [cappedPoissonSum, hp, ite_false, poissonIncrement]
      ring

theorem cappedPoissonSum_abs_le {h : State → ℝ} {B : ℝ}
    (hh : ∀ p, |h p| ≤ B) (L : ℕ) (p : State) (n : ℕ) (W : Tape) :
    |cappedPoissonSum h n L p W| ≤ |poissonClock h L p n W| + 2 * B := by
  have hi := poissonRun_telescope h n (poissonInitial L p) W
  change poissonClock h L p n W = 0 + cappedPoissonSum h n L p W +
    h (driverRun (poissonStep h) n (poissonInitial L p) W).state - h p at hi
  have heq : cappedPoissonSum h n L p W = poissonClock h L p n W -
    h (driverRun (poissonStep h) n (poissonInitial L p) W).state + h p := by linarith
  rw [heq]
  have ht := abs_add_le (poissonClock h L p n W -
    h (driverRun (poissonStep h) n (poissonInitial L p) W).state) (h p)
  have hs := abs_sub_le (poissonClock h L p n W) 0
    (h (driverRun (poissonStep h) n (poissonInitial L p) W).state)
  simp only [sub_zero, zero_sub, abs_neg] at hs
  linarith [hh (driverRun (poissonStep h) n (poissonInitial L p) W).state, hh p]

def positivePoissonDrift (h : State → ℝ) (p : State) : ℝ :=
  if p.level = 0 then 0 else h p - Binary.avg advance h p

/-- The cap is imposed before observing the trajectory. On paths using
fewer directions it retains the complete literal raw drift sum. -/
theorem cappedPoissonSum_eq_pathCount (h : State → ℝ) (n L : ℕ) (p : State) (W : Tape)
    (hc : directionCount n p W < L) :
    cappedPoissonSum h n L p W = pathCount (positivePoissonDrift h) n p W := by
  induction n generalizing L p W with
  | zero => rfl
  | succ n ih =>
    by_cases hp : p.level = 0
    · have hb := Collatz.N04EpochExtraction.pathCount_boundary
        (reward := positivePoissonDrift h)
        (fun q hq => by simp [positivePoissonDrift, hq]) (n + 1) p hp W
      rw [cappedPoissonSum_terminal h (n + 1) L p W (Or.inl hp), hb]
    · have hL : L ≠ 0 := by omega
      have ht : directionCount n (advance p (W 0)) (shift 1 W) <
          L - directionIndicator p := by
        rw [directionCount, excursionStep, ite_eq_right hp] at hc
        omega
      simp only [cappedPoissonSum, hp, hL, or_self, ite_false,
        pathCount, positivePoissonDrift]
      rw [excursionStep, ite_eq_right hp, ih _ _ _ ht]

theorem poissonClock_square_submartingale (h : State → ℝ) (L : ℕ) (p : State) :
    Submartingale (fun n W => ‖poissonClock h L p n W‖ ^ 2)
      clockFiltration clockTapeLaw := by
  have hX := poissonClock_martingale h L p
  have hi (n : ℕ) : Integrable (fun W => ‖poissonClock h L p n W‖ ^ 2) clockTapeLaw := by
    simpa only [Real.norm_eq_abs, sq_abs, poissonClock] using
      integrable_driverReward (poissonStep h) n (poissonInitial L p) (fun c => c.value ^ 2)
  refine ⟨fun n => (hX.1 n).norm.pow 2, ?_, hi⟩
  intro i j hij
  have hint : Integrable (fun W => ‖poissonClock h L p j W‖ ^ (2 : ℝ)) clockTapeLaw := by
    simpa only [Real.rpow_two] using hi j
  have ht := Integrable.norm_condExp_rpow_le (m := clockFiltration i)
    (f := poissonClock h L p j) (by norm_num : (1 : ℝ) ≤ 2) hint
  filter_upwards [ht, hX.condExp_ae_eq hij] with W hW heq
  simpa only [Real.rpow_two, heq] using hW

theorem poissonClock_squared_maximal {h : State → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hh : ∀ p, |h p| ≤ B) (L : ℕ) (p : State) (eps : ℝ≥0) (N : ℕ) :
    (eps ^ 2) * clockTapeLaw {W | ∃ n ≤ N, (eps : ℝ) ≤ |poissonClock h L p n W|} ≤
      ENNReal.ofReal (4 * B ^ 2 * (payment p + 20 * walkBudget L p.level)) := by
  have hs := poissonClock_square_submartingale h L p
  have hm := maximal_ineq hs (fun n W => sq_nonneg _) (ε := eps ^ 2) N
  have heq : {W | ((eps ^ 2 : ℝ≥0) : ℝ) ≤
      (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun n => ‖poissonClock h L p n W‖ ^ 2)} =
      {W | ∃ n ≤ N, (eps : ℝ) ≤ |poissonClock h L p n W|} := by
    ext W
    simp only [Set.mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_range,
      Nat.lt_succ_iff, NNReal.coe_pow, Real.norm_eq_abs]
    constructor
    · rintro ⟨n, hn, he⟩
      exact ⟨n, hn, (sq_le_sq₀ eps.property (abs_nonneg _)).mp he⟩
    · rintro ⟨n, hn, he⟩
      exact ⟨n, hn, (sq_le_sq₀ eps.property (abs_nonneg _)).mpr he⟩
  rw [heq] at hm
  have hi : Integrable (fun W => ‖poissonClock h L p N W‖ ^ 2) clockTapeLaw := by
    simpa only [Real.norm_eq_abs, sq_abs, poissonClock] using
      integrable_driverReward (poissonStep h) N (poissonInitial L p) (fun c => c.value ^ 2)
  have hle := (setIntegral_le_integral
    (s := {W | ∃ n ≤ N, (eps : ℝ) ≤ |poissonClock h L p n W|}) hi
    (Eventually.of_forall (fun W => sq_nonneg _))).trans
      (by simpa only [Real.norm_eq_abs, sq_abs] using
        poissonClock_second_moment_le hB hh L p N)
  simpa only [ENNReal.coe_pow] using hm.trans (ENNReal.ofReal_le_ofReal hle)

/-- One estimate pays every actual random raw endpoint before the direction
cap, without conditioning a holding time on future survival. -/
theorem poissonClock_squared_maximal_all_raw {h : State → ℝ} {B : ℝ}
    (hB : 0 ≤ B) (hh : ∀ p, |h p| ≤ B) (L : ℕ) (p : State) (eps : ℝ≥0) :
    (eps ^ 2) * clockTapeLaw {W | ∃ n, (eps : ℝ) ≤ |poissonClock h L p n W|} ≤
      ENNReal.ofReal (4 * B ^ 2 * (payment p + 20 * walkBudget L p.level)) := by
  let A (N : ℕ) : Set Tape := {W | ∃ n ≤ N, (eps : ℝ) ≤ |poissonClock h L p n W|}
  have hm : Monotone A := by
    intro N M hNM W hW
    obtain ⟨n, hn, he⟩ := hW
    exact ⟨n, hn.trans hNM, he⟩
  have heq : {W | ∃ n, (eps : ℝ) ≤ |poissonClock h L p n W|} = ⋃ N, A N := by
    ext W
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A]
    constructor
    · rintro ⟨n, he⟩
      exact ⟨n, n, le_rfl, he⟩
    · rintro ⟨N, n, _, he⟩
      exact ⟨n, he⟩
  rw [heq, hm.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le (fun N => poissonClock_squared_maximal hB hh L p eps N)

end
end Collatz.N04RawPoissonMartingale
