import Collatz.N04ValuationTailProfile
import Collatz.N04RawPoissonMartingale

/-!
# Direction-paid concentration of the actual valuation-tail corrector

The driver reads the real departure bit and then the successive raw bits.
It tests the direction budget before each fresh bit. Horizontal steps have
zero noise, so the quadratic payment counts directions rather than raw time.
The level guard makes the kernel estimate global; the reachability invariant
proves that this guard never alters an excursion with `K < cap`.

This implements the concentration mechanism of Lemma W in
`artifacts/n04-h2-1004/working.md`, on the actual raw tape.
-/

namespace Collatz.N04ValuationTailConcentration

noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open Collatz.ShortcutPair Collatz.N04ClockMartingale Collatz.N04StoppedFreshTape
open Collatz.N04ExcursionProcess Collatz.N04EpochExtraction
open Collatz.N04StoppedHoldingMoments Collatz.N04StoppedClockMartingale
open Collatz.N04DeparturePayloads Collatz.N04DirectionExtraction
open Collatz.N04EpochTransition
open Collatz.N04ValuationTailControl Collatz.N04ValuationTailProfile
open scoped BigOperators NNReal ENNReal Classical

def tailPotential (k : ℕ) : State → ℝ := rawCorrector (tailProfile k) (tailMean k)
def tailReward (k : ℕ) : State → ℝ := interiorReward (tailProfile k) (tailMean k)

def tailNoise (k : ℕ) (p : State) (b : Bool) : ℝ :=
  tailPotential k (excursionStep p b) - Binary.avg excursionStep (tailPotential k) p

theorem tailNoise_sum (k : ℕ) (p : State) :
    tailNoise k p false + tailNoise k p true = 0 := by
  unfold tailNoise Binary.avg
  ring

theorem tailNoise_eq (k : ℕ) (p : State) (b : Bool) :
    tailNoise k p b = tailPotential k (excursionStep p b) -
      tailPotential k p - tailReward k p := by
  unfold tailNoise tailPotential tailReward
  rw [rawCorrector_drift]
  ring

theorem tailNoise_holding (k : ℕ) (p : State) (hd : p.offset % 2 = 0) (b : Bool) :
    tailNoise k p b = 0 := by
  unfold tailNoise tailPotential Binary.avg
  rw [rawCorrector_holding _ _ p hd b, rawCorrector_holding _ _ p hd false,
    rawCorrector_holding _ _ p hd true]
  ring

theorem incrementBudget_nonneg (k m : ℕ) : 0 ≤ incrementBudget k m := by
  unfold incrementBudget
  positivity

/-- Centering a two-point increment costs no extra factor: both increments
lie in `[-B,B]`, so their half-difference has absolute value at most `B`. -/
theorem tailNoise_abs_le (k cap : ℕ) (hk : 3 ≤ k) (p : State)
    (hp : p.level ≤ cap + 1) (b : Bool) : |tailNoise k p b| ≤ incrementBudget k cap := by
  have hp' : p.level ≤ 2 * cap + 2 := by omega
  have h0 := abs_le.mp (tailProfile_raw_increment_bound k cap hk p hp' false)
  have h1 := abs_le.mp (tailProfile_raw_increment_bound k cap hk p hp' true)
  unfold tailNoise tailPotential Binary.avg
  rw [abs_le]
  cases b <;> constructor <;> linarith

structure TailState where
  state : State
  remaining : ℕ
  value : ℝ
  directions : ℕ
  departure : Bool

def tailDone (cap : ℕ) (c : TailState) : Prop :=
  c.state.level = 0 ∨ c.remaining = 0 ∨ cap + 1 < c.state.level

/-- Departure is separately allowed and contributes zero noise. The
positive excursion freezes before a boundary coast or an exhausted cap. -/
def tailStep (k cap : ℕ) (c : TailState) (b : Bool) : TailState :=
  if c.departure = true then
    ⟨advance c.state b, c.remaining, c.value, c.directions, false⟩
  else if tailDone cap c then c else
    ⟨excursionStep c.state b, c.remaining - directionIndicator c.state,
      c.value + tailNoise k c.state b, c.directions + directionIndicator c.state, false⟩

def tailInitial (cap : ℕ) (d : ℤ) : TailState := ⟨⟨0, d⟩, cap, 0, 0, true⟩

def tailClock (k cap : ℕ) (d : ℤ) (n : ℕ) (W : Tape) : ℝ :=
  (driverRun (tailStep k cap) n (tailInitial cap d) W).value

theorem tailValue_harmonic (k cap : ℕ) (c : TailState) :
    Binary.avg (tailStep k cap) TailState.value c = c.value := by
  by_cases hdep : c.departure = true
  · simp only [Binary.avg, tailStep, hdep, ite_true]
    ring
  · by_cases hc : tailDone cap c
    · simp only [Binary.avg, tailStep, hdep, Bool.false_eq_true, hc, ite_false, ite_true]
      ring
    · have hi := tailNoise_sum k c.state
      simp only [Binary.avg, tailStep, hdep, Bool.false_eq_true, hc, ite_false]
      linarith

theorem tailClock_martingale (k cap : ℕ) (d : ℤ) :
    Martingale (tailClock k cap d) clockFiltration clockTapeLaw :=
  driver_harmonic_martingale (tailStep k cap) (tailInitial cap d)
    TailState.value (tailValue_harmonic k cap)

def tailQuadratic (k cap : ℕ) (c : TailState) : ℝ :=
  c.value ^ 2 - incrementBudget k cap ^ 2 * (c.directions : ℝ)

/-- Each direction pays `B²`; each horizontal raw bit pays exactly zero. -/
theorem tailQuadratic_superharmonic (k cap : ℕ) (hk : 3 ≤ k) (c : TailState) :
    Binary.avg (tailStep k cap) (tailQuadratic k cap) c ≤ tailQuadratic k cap c := by
  by_cases hdep : c.departure = true
  · simp only [Binary.avg, tailStep, hdep, ite_true, tailQuadratic]
    linarith
  · by_cases hc : tailDone cap c
    · simp only [Binary.avg, tailStep, hdep, Bool.false_eq_true, hc, ite_false, ite_true]
      linarith
    · have hp : c.state.level ≠ 0 := fun h => hc (Or.inl h)
      have hl : c.state.level ≤ cap + 1 := by
        by_contra h
        exact hc (Or.inr (Or.inr (by omega)))
      by_cases hd : c.state.offset % 2 = 0
      · have hi : directionIndicator c.state = 0 := by simp [directionIndicator, hd]
        simp only [Binary.avg, tailStep, hdep, Bool.false_eq_true, hc, ite_false, tailQuadratic,
          tailNoise_holding k c.state hd, hi, add_zero]
        linarith
      · have hi : directionIndicator c.state = 1 := by
          simp [directionIndicator, hd, show 0 < c.state.level by omega]
        have hsum := tailNoise_sum k c.state
        have hcross : 2 * c.value * (tailNoise k c.state false + tailNoise k c.state true) = 0 := by
          rw [hsum]
          ring
        have h0 := (sq_le_sq₀ (abs_nonneg _) (incrementBudget_nonneg k cap)).mpr
          (tailNoise_abs_le k cap hk c.state hl false)
        have h1 := (sq_le_sq₀ (abs_nonneg _) (incrementBudget_nonneg k cap)).mpr
          (tailNoise_abs_le k cap hk c.state hl true)
        simp only [sq_abs] at h0 h1
        simp only [Binary.avg, tailStep, hdep, Bool.false_eq_true, hc, ite_false, tailQuadratic, hi,
          Nat.cast_add, Nat.cast_one]
        nlinarith [hcross]

theorem tailStep_budget (k cap : ℕ) (c : TailState)
    (hc : c.directions + c.remaining ≤ cap) (b : Bool) :
    (tailStep k cap c b).directions + (tailStep k cap c b).remaining ≤ cap := by
  by_cases hdep : c.departure = true
  · simpa only [tailStep, hdep, ite_true] using hc
  · by_cases hd : tailDone cap c
    · simpa only [tailStep, hdep, Bool.false_eq_true, hd, ite_false, ite_true] using hc
    · have hr : c.remaining ≠ 0 := fun h => hd (Or.inr (Or.inl h))
      have hi := directionIndicator_le_one c.state
      simp only [tailStep, hdep, Bool.false_eq_true, hd, ite_false]
      omega

theorem expect_tailDirections_le (k cap n : ℕ) (c : TailState)
    (hc : c.directions + c.remaining ≤ cap) :
    Binary.expect (tailStep k cap) n (fun c => (c.directions : ℝ)) c ≤ cap := by
  induction n generalizing c with
  | zero => change (c.directions : ℝ) ≤ cap; exact_mod_cast (by omega : c.directions ≤ cap)
  | succ n ih =>
    have h0 := ih _ (tailStep_budget k cap c hc false)
    have h1 := ih _ (tailStep_budget k cap c hc true)
    simp only [Binary.expect_succ, Binary.avg]
    linarith

/-- A raw-horizon-uniform bound, with no holding-time payment. -/
theorem tailClock_second_moment_le (k cap : ℕ) (hk : 3 ≤ k) (d : ℤ) (n : ℕ) :
    (∫ W, tailClock k cap d n W ^ 2 ∂clockTapeLaw) ≤
      incrementBudget k cap ^ 2 * (cap : ℝ) := by
  have hs := N04RawPoissonMartingale.expect_superharmonic (tailStep k cap)
    (tailQuadratic k cap) (tailQuadratic_superharmonic k cap hk) n (tailInitial cap d)
  have hzero : tailQuadratic k cap (tailInitial cap d) = 0 := by
    simp [tailQuadratic, tailInitial]
  rw [hzero] at hs
  have hsplit : tailQuadratic k cap = fun c => c.value ^ 2 -
      incrementBudget k cap ^ 2 * (c.directions : ℝ) := rfl
  rw [hsplit, binary_expect_sub, Binary.expect_smul] at hs
  have hi := integral_driverRun (tailStep k cap) n (tailInitial cap d) (fun c => c.value ^ 2)
  change (∫ W, tailClock k cap d n W ^ 2 ∂clockTapeLaw) = _ at hi
  rw [hi]
  have hb := mul_le_mul_of_nonneg_left
    (expect_tailDirections_le k cap n (tailInitial cap d) (by simp [tailInitial]))
    (sq_nonneg (incrementBudget k cap))
  linarith

theorem tailClock_square_submartingale (k cap : ℕ) (d : ℤ) :
    Submartingale (fun n W => ‖tailClock k cap d n W‖ ^ 2)
      clockFiltration clockTapeLaw := by
  have hX := tailClock_martingale k cap d
  have hi (n : ℕ) : Integrable (fun W => ‖tailClock k cap d n W‖ ^ 2) clockTapeLaw := by
    simpa only [Real.norm_eq_abs, sq_abs, tailClock] using
      integrable_driverReward (tailStep k cap) n (tailInitial cap d) (fun c => c.value ^ 2)
  refine ⟨fun n => (hX.1 n).norm.pow 2, ?_, hi⟩
  intro i j hij
  have hint : Integrable (fun W => ‖tailClock k cap d j W‖ ^ (2 : ℝ)) clockTapeLaw := by
    simpa only [Real.rpow_two] using hi j
  have ht := Integrable.norm_condExp_rpow_le (m := clockFiltration i)
    (f := tailClock k cap d j) (by norm_num : (1 : ℝ) ≤ 2) hint
  filter_upwards [ht, hX.condExp_ae_eq hij] with W hW heq
  simpa only [Real.rpow_two, heq] using hW

theorem tailClock_squared_maximal (k cap : ℕ) (hk : 3 ≤ k)
    (d : ℤ) (eps : ℝ≥0) (N : ℕ) :
    (eps ^ 2) * clockTapeLaw {W | ∃ n ≤ N, (eps : ℝ) ≤ |tailClock k cap d n W|} ≤
      ENNReal.ofReal (incrementBudget k cap ^ 2 * (cap : ℝ)) := by
  have hs := tailClock_square_submartingale k cap d
  have hm := maximal_ineq hs (fun n W => sq_nonneg _) (ε := eps ^ 2) N
  have heq : {W | ((eps ^ 2 : ℝ≥0) : ℝ) ≤
      (Finset.range (N + 1)).sup' Finset.nonempty_range_add_one
        (fun n => ‖tailClock k cap d n W‖ ^ 2)} =
      {W | ∃ n ≤ N, (eps : ℝ) ≤ |tailClock k cap d n W|} := by
    ext W
    simp only [Set.mem_ofPred_eq, Finset.le_sup'_iff, Finset.mem_range,
      Nat.lt_succ_iff, NNReal.coe_pow, Real.norm_eq_abs]
    constructor
    · rintro ⟨n, hn, he⟩
      exact ⟨n, hn, (sq_le_sq₀ eps.property (abs_nonneg _)).mp he⟩
    · rintro ⟨n, hn, he⟩
      exact ⟨n, hn, (sq_le_sq₀ eps.property (abs_nonneg _)).mpr he⟩
  rw [heq] at hm
  have hi : Integrable (fun W => ‖tailClock k cap d N W‖ ^ 2) clockTapeLaw := by
    simpa only [Real.norm_eq_abs, sq_abs, tailClock] using
      integrable_driverReward (tailStep k cap) N (tailInitial cap d) (fun c => c.value ^ 2)
  have hle := (setIntegral_le_integral
    (s := {W | ∃ n ≤ N, (eps : ℝ) ≤ |tailClock k cap d n W|}) hi
    (Eventually.of_forall (fun W => sq_nonneg _))).trans
      (by simpa only [Real.norm_eq_abs, sq_abs] using tailClock_second_moment_le k cap hk d N)
  simpa only [ENNReal.coe_pow] using hm.trans (ENNReal.ofReal_le_ofReal hle)

/-- Every raw endpoint is covered with the same direction-linear numerator. -/
theorem tailClock_squared_maximal_all_raw (k cap : ℕ) (hk : 3 ≤ k)
    (d : ℤ) (eps : ℝ≥0) :
    (eps ^ 2) * clockTapeLaw {W | ∃ n, (eps : ℝ) ≤ |tailClock k cap d n W|} ≤
      ENNReal.ofReal (incrementBudget k cap ^ 2 * (cap : ℝ)) := by
  let A (N : ℕ) : Set Tape := {W | ∃ n ≤ N, (eps : ℝ) ≤ |tailClock k cap d n W|}
  have hm : Monotone A := by
    intro N M hNM W hW
    obtain ⟨n, hn, he⟩ := hW
    exact ⟨n, hn.trans hNM, he⟩
  have heq : {W | ∃ n, (eps : ℝ) ≤ |tailClock k cap d n W|} = ⋃ N, A N := by
    ext W
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, A]
    constructor
    · rintro ⟨n, he⟩
      exact ⟨n, n, le_rfl, he⟩
    · rintro ⟨N, n, _, he⟩
      exact ⟨n, he⟩
  rw [heq, hm.measure_iUnion, ENNReal.mul_iSup]
  exact iSup_le (fun N => tailClock_squared_maximal k cap hk d eps N)

theorem excursionStep_level_le (p : State) (b : Bool) :
    (excursionStep p b).level ≤ p.level + directionIndicator p := by
  by_cases hp : p.level = 0
  · simp [excursionStep, directionIndicator, hp]
  · by_cases hd : p.offset % 2 = 0
    · simp only [excursionStep, hp, ite_false]
      rw [Holding.advance_level_even hd b]
      simp [directionIndicator, hd]
    · have hi : directionIndicator p = 1 := by
        simp [directionIndicator, hd, show 0 < p.level by omega]
      simp only [excursionStep, hp, ite_false, hi]
      cases b
      · rw [Holding.advance_level_odd_false hd]
      · rw [Holding.advance_level_odd_true (show 0 < p.level by omega) hd]
        omega

theorem tailRun_terminal (k cap n : ℕ) (c : TailState)
    (hdep : c.departure = false) (hc : tailDone cap c) (W : Tape) :
    driverRun (tailStep k cap) n c W = c := by
  induction n generalizing W with
  | zero => rfl
  | succ n ih =>
    rw [driverRun, tailStep, ite_eq_right (by simp [hdep]), ite_eq_left hc]
    exact ih (shift 1 W)

theorem tailReward_boundary (k : ℕ) (p : State) (hp : p.level = 0) : tailReward k p = 0 := by
  simp [tailReward, interiorReward, hp]

/-- Reachability and compensation on the literal excursion. The strict
direction count prevents exhausting the cap at any earlier raw prefix. -/
theorem tailRun_actual (k cap n : ℕ) (c : TailState) (W : Tape)
    (hdep : c.departure = false) (hlevel : c.state.level + c.remaining ≤ cap + 1)
    (hcount : directionCount n c.state W < c.remaining) :
    (driverRun (tailStep k cap) n c W).state = excursionState n c.state W ∧
    (driverRun (tailStep k cap) n c W).value = c.value +
      tailPotential k (excursionState n c.state W) - tailPotential k c.state -
      pathCount (tailReward k) n c.state W := by
  induction n generalizing c W with
  | zero => simp [driverRun, excursionState, pathCount]
  | succ n ih =>
    by_cases hp : c.state.level = 0
    · rw [tailRun_terminal k cap (n + 1) c hdep (Or.inl hp) W,
        excursionState_zero_level (n + 1) c.state W hp,
        pathCount_boundary (tailReward_boundary k) (n + 1) c.state hp W]
      constructor
      · rfl
      · ring
    · have hr : c.remaining ≠ 0 := by omega
      have hdone : ¬tailDone cap c := by
        intro h
        rcases h with h | h | h <;> omega
      have hi := directionIndicator_le_one c.state
      have hstep := excursionStep_level_le c.state (W 0)
      have hnext : (excursionStep c.state (W 0)).level +
          (c.remaining - directionIndicator c.state) ≤ cap + 1 := by omega
      have ht : directionCount n (excursionStep c.state (W 0)) (shift 1 W) <
          c.remaining - directionIndicator c.state := by
        rw [directionCount] at hcount
        omega
      let c' : TailState := ⟨excursionStep c.state (W 0),
        c.remaining - directionIndicator c.state, c.value + tailNoise k c.state (W 0),
        c.directions + directionIndicator c.state, false⟩
      have hrec := ih c' (shift 1 W) rfl hnext ht
      have heq : tailStep k cap c (W 0) = c' := by
        simp only [tailStep, hdep, Bool.false_eq_true, ite_false, hdone]
        rfl
      rw [driverRun, heq]
      constructor
      · exact hrec.1
      · rw [hrec.2]
        change c.value + tailNoise k c.state (W 0) +
          tailPotential k (excursionState n (excursionStep c.state (W 0)) (shift 1 W)) -
          tailPotential k (excursionStep c.state (W 0)) -
          pathCount (tailReward k) n (excursionStep c.state (W 0)) (shift 1 W) = _
        rw [tailNoise_eq]
        simp only [excursionState, pathCount]
        ring

/-- The real departure supplies level one, potential zero, and the same
tape shift used by `completedReward`. No departure law is assumed. -/
theorem tailClock_completed_identity (k cap : ℕ) (x : OddOffset) (W : Tape)
    (hW : returns x W) (hK : K x W < cap) :
    tailClock k cap (x : ℤ) ((firstReturn (x, W) - 1) + 1) W =
      -completedReward (tailReward k) x W := by
  let c : TailState := ⟨start x W, cap, 0, 0, false⟩
  have hc : (start x W).level + cap ≤ cap + 1 := by rw [start_level]; omega
  have hr := tailRun_actual k cap (firstReturn (x, W) - 1) c (shift 1 W) rfl hc hK
  have hz := at_firstReturn_zero x W hW
  have hstart : tailPotential k (start x W) = 0 := by
    unfold tailPotential rawCorrector waitingValue
    rw [start_level]
    simp [levelCorrector_zero]
  have hend : tailPotential k (excursionState (firstReturn (x, W) - 1)
      (start x W) (shift 1 W)) = 0 := by
    simp [tailPotential, rawCorrector, waitingValue, hz]
  have heq : tailStep k cap (tailInitial cap (x : ℤ)) (W 0) = c := by
    simp [tailStep, tailInitial, start, c]
  unfold tailClock
  rw [driverRun, heq, hr.2]
  change 0 + tailPotential k (excursionState (firstReturn (x, W) - 1)
      (start x W) (shift 1 W)) - tailPotential k (start x W) -
      pathCount (tailReward k) (firstReturn (x, W) - 1) (start x W) (shift 1 W) = _
  rw [hend, hstart]
  simp [completedReward, N04ValuationTailControl.departedReward]

/-- The consumer is the full sum of the source profile over `J ≥ 1`,
minus its exact density times the number of those actual epoch visits. -/
theorem completedTail_raw_sum (k : ℕ) (x : OddOffset) (W : Tape) :
    completedReward (tailReward k) x W =
      (∑ r ∈ Finset.range (firstReturn (x, W) - 1),
        if integerEpoch (rawFutureState x (r + 1) W) ∧
            1 < (rawFutureState x (r + 1) W).level then
          tailProfile k (((rawFutureState x (r + 1) W).level - 1) / 2) else 0) -
      tailMean k * (∑ r ∈ Finset.range (firstReturn (x, W) - 1),
        if integerEpoch (rawFutureState x (r + 1) W) ∧
            1 < (rawFutureState x (r + 1) W).level then (1 : ℝ) else 0) := by
  have hpoint (p : State) : tailReward k p =
      (if integerEpoch p ∧ 1 < p.level then tailProfile k ((p.level - 1) / 2) else 0) -
      tailMean k * (if integerEpoch p ∧ 1 < p.level then (1 : ℝ) else 0) := by
    unfold tailReward interiorReward
    split_ifs <;> ring
  simp only [completedReward, N04ValuationTailControl.departedReward, pathCount_eq_sum]
  have hsum : (∑ r ∈ Finset.range (firstReturn (x, W) - 1),
      tailReward k (excursionState r (start x W) (shift 1 W))) =
      ∑ r ∈ Finset.range (firstReturn (x, W) - 1),
        tailReward k (rawFutureState x (r + 1) W) := by
    apply Finset.sum_congr rfl
    intro r hr
    rw [excursionState_before_firstReturn x W r (by
      have := Finset.mem_range.mp hr
      omega)]
  rw [hsum]
  simp_rw [hpoint]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum]

/-- Complete first-return centered valuation tail, on the actual start and
actual tape, paid by a direction cap. The `returns` premise is inside the
event, rather than a conditional law or a supplied stopping-time adapter. -/
theorem completedTail_squared_bound (k cap : ℕ) (hk : 3 ≤ k)
    (x : OddOffset) (eps : ℝ≥0) :
    (eps ^ 2) * clockTapeLaw {W | returns x W ∧ K x W < cap ∧
      (eps : ℝ) ≤ |completedReward (tailReward k) x W|} ≤
      ENNReal.ofReal (incrementBudget k cap ^ 2 * (cap : ℝ)) := by
  have hsub : {W | returns x W ∧ K x W < cap ∧
      (eps : ℝ) ≤ |completedReward (tailReward k) x W|} ⊆
      {W | ∃ n, (eps : ℝ) ≤ |tailClock k cap (x : ℤ) n W|} := by
    intro W hW
    refine ⟨(firstReturn (x, W) - 1) + 1, ?_⟩
    rw [tailClock_completed_identity k cap x W hW.1 hW.2.1, abs_neg]
    exact hW.2.2
  exact (mul_le_mul_of_nonneg_left (measure_mono (μ := clockTapeLaw) hsub)
    (by positivity : 0 ≤ (eps ^ 2 : ℝ≥0∞))).trans
    (tailClock_squared_maximal_all_raw k cap hk (x : ℤ) eps)

end
end Collatz.N04ValuationTailConcentration
