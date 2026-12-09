import Collatz.N04SmallWalkBudget
import Collatz.N04EpochTransition
import Collatz.N04EvenClockControl

/-!
# Actual low-level occupation payment and raw Poisson correctors

The low-level count is a literal first-return raw reward. Its expectation
is bounded using the existing actual two-visit Green bound and Fatou.
The Poisson corrector is extended through holdings with `waitingValue`;
the actual raw drift is proved without supplying a direction-tape law.
-/

namespace Collatz.N04ValuationTailControl

noncomputable section

open Set MeasureTheory Filter ProbabilityTheory
open Collatz.ShortcutPair Collatz.N04ClockMartingale Collatz.N04StoppedFreshTape
open Collatz.N04ExcursionProcess Collatz.N04EpochExtraction
open Collatz.N04StoppedHoldingMoments Collatz.N04DeparturePayloads
open Collatz.N04DirectionExtraction Collatz.N04KilledEpochOccupation
open Collatz.N04EpochTransition
open scoped BigOperators Classical Topology

/-- A finite literal postdeparture raw reward, with the departure excluded. -/
def departedReward (reward : State → ℝ) (N : ℕ) (x : OddOffset) (W : Tape) : ℝ :=
  pathCount reward N (start x W) (shift 1 W)

theorem measurable_departedReward (reward : State → ℝ) (N : ℕ) (x : OddOffset) :
    Measurable (departedReward reward N x) := by
  have heq : departedReward reward N x = fun W => if W 0 = true then
      pathCount reward N (advance ⟨0, (x : ℤ)⟩ true) (shift 1 W)
    else pathCount reward N (advance ⟨0, (x : ℤ)⟩ false) (shift 1 W) := by
    funext W
    cases hb : W 0 <;> simp [departedReward, start, hb]
  rw [heq]
  exact Measurable.ite (measurableSet_bitEvent true)
    ((measurable_pathCount reward N _).comp (measurable_shift 1))
    ((measurable_pathCount reward N _).comp (measurable_shift 1))

theorem departedReward_bounds {reward : State → ℝ}
    (hr : ∀ p, 0 ≤ reward p ∧ reward p ≤ 1) (N : ℕ) (x : OddOffset) (W : Tape) :
    0 ≤ departedReward reward N x W ∧ departedReward reward N x W ≤ N :=
  pathCount_nonneg_le hr N _ _

theorem integrable_departedReward {reward : State → ℝ}
    (hr : ∀ p, 0 ≤ reward p ∧ reward p ≤ 1) (N : ℕ) (x : OddOffset) :
    Integrable (departedReward reward N x) clockTapeLaw := by
  apply Integrable.of_bound (measurable_departedReward reward N x).aestronglyMeasurable (N : ℝ)
  exact ae_of_all _ (fun W => by
    rw [Real.norm_eq_abs, abs_of_nonneg (departedReward_bounds hr N x W).1]
    exact (departedReward_bounds hr N x W).2)

/-- Complete reward before the literal first return; no coast is included. -/
def completedReward (reward : State → ℝ) (x : OddOffset) (W : Tape) : ℝ :=
  departedReward reward (firstReturn (x, W) - 1) x W

theorem measurable_completedReward (reward : State → ℝ) (x : OddOffset) :
    Measurable (completedReward reward x) := by
  have hr : Measurable (fun W : Tape => firstReturn (x, W) - 1) :=
    (measurable_of_countable (fun r : ℕ => r - 1)).comp
      (measurable_firstReturn.comp (measurable_const.prodMk measurable_id))
  have hm : Measurable (fun p : Tape × ℕ => departedReward reward p.2 x p.1) :=
    measurable_from_prod_countable_left (fun N => measurable_departedReward reward N x)
  exact hm.comp (measurable_id.prodMk hr)

theorem pathCount_succ_end (reward : State → ℝ) (N : ℕ) (p : State) (Z : Tape) :
    pathCount reward (N + 1) p Z =
      pathCount reward N p Z + reward (excursionState N p Z) := by
  simp only [pathCount_eq_sum, Finset.sum_range_succ]

theorem pathCount_stable {reward : State → ℝ}
    (hr0 : ∀ p, p.level = 0 → reward p = 0)
    (N J : ℕ) (p : State) (Z : Tape) (hN : (excursionState N p Z).level = 0) :
    pathCount reward (N + J) p Z = pathCount reward N p Z := by
  induction J with
  | zero => simp
  | succ J ih =>
    rw [Nat.add_succ, pathCount_succ_end, ih,
      excursionState_zero_level_persist N J p Z hN, hr0 _ hN, add_zero]

theorem departedReward_eventually {reward : State → ℝ}
    (hr0 : ∀ p, p.level = 0 → reward p = 0)
    (x : OddOffset) (W : Tape) (hW : returns x W) :
    ∀ᶠ N : ℕ in atTop, departedReward reward N x W = completedReward reward x W := by
  filter_upwards [eventually_ge_atTop (firstReturn (x, W) - 1)] with N hN
  simp only [completedReward, departedReward]
  have heq : N = (firstReturn (x, W) - 1) + (N - (firstReturn (x, W) - 1)) := by omega
  rw [heq]
  exact pathCount_stable hr0 _ _ _ _ (at_firstReturn_zero x W hW)

/-- Uniform finite reward budgets pass to the actual completion by Fatou.
No completed reward integrability is assumed. -/
theorem completedReward_budget {reward : State → ℝ}
    (hr : ∀ p, 0 ≤ reward p ∧ reward p ≤ 1)
    (hr0 : ∀ p, p.level = 0 → reward p = 0)
    (x : OddOffset) {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ N, (∫ W, departedReward reward N x W ∂clockTapeLaw) ≤ B) :
    Integrable (completedReward reward x) clockTapeLaw ∧
      (∫ W, completedReward reward x W ∂clockTapeLaw) ≤ B := by
  apply N04DepartureMoments.integrable_of_eventually_constant_bounds
    (departedReward reward · x) (completedReward reward x) B hB
  · exact fun N => measurable_departedReward reward N x
  · exact fun N => integrable_departedReward hr N x
  · exact fun N W => (departedReward_bounds hr N x W).1
  · exact measurable_completedReward reward x
  · exact fun W => (departedReward_bounds hr _ x W).1
  · exact hb
  · filter_upwards [returns_ae x] with W hW
    exact departedReward_eventually hr0 x W hW

theorem integral_departed_level_visits_le_two (j N : ℕ) (x : OddOffset) :
    (∫ W, departedReward (canonicalVisitReward (2 * j + 1)) N x W ∂clockTapeLaw) ≤ 2 := by
  unfold departedReward start
  rw [integral_branch_future _
    (fun b => measurable_pathCount _ N _)
    (fun b => integrable_pathCount (canonicalVisitReward_bounds _) N _)]
  have hlevel (b : Bool) : (advance ⟨0, (x : ℤ)⟩ b).level = 1 := by
    cases b <;> simp [advance, x.property]
  have hbound (b : Bool) :
      (∫ W, pathCount (canonicalVisitReward (2 * j + 1)) N
        (advance ⟨0, (x : ℤ)⟩ b) W ∂clockTapeLaw) ≤ 2 := by
    have heq : advance ⟨0, (x : ℤ)⟩ b =
        ⟨1, (advance ⟨0, (x : ℤ)⟩ b).offset⟩ := by
      have hl := hlevel b
      cases hp : advance ⟨0, (x : ℤ)⟩ b
      simp only [hp] at hl
      simp [hl]
    rw [heq]
    exact integral_epoch_level_visits_le_two j N _
  linarith [hbound false, hbound true]

theorem completed_level_visits_budget (j : ℕ) (x : OddOffset) :
    Integrable (completedReward (canonicalVisitReward (2 * j + 1)) x) clockTapeLaw ∧
      (∫ W, completedReward (canonicalVisitReward (2 * j + 1)) x W ∂clockTapeLaw) ≤ 2 := by
  apply completedReward_budget (canonicalVisitReward_bounds _) _ x (by norm_num)
    (fun N => integral_departed_level_visits_le_two j N x)
  intro p hp
  simp [canonicalVisitReward, hp]

/-- All actual odd epochs with chart level J at most C, including J=0. -/
def lowVisits (C : ℕ) (x : OddOffset) (W : Tape) : ℝ :=
  ∑ j ∈ Finset.range (C + 1), completedReward (canonicalVisitReward (2 * j + 1)) x W

theorem lowVisits_nonneg (C : ℕ) (x : OddOffset) (W : Tape) : 0 ≤ lowVisits C x W := by
  apply Finset.sum_nonneg
  intro j _
  exact (departedReward_bounds (canonicalVisitReward_bounds _) _ x W).1

theorem measurable_lowVisits (C : ℕ) (x : OddOffset) : Measurable (lowVisits C x) :=
  Finset.measurable_sum _ (fun _j _ => measurable_completedReward _ x)

theorem integrable_lowVisits (C : ℕ) (x : OddOffset) :
    Integrable (lowVisits C x) clockTapeLaw :=
  integrable_finsetSum _ (fun j _ => (completed_level_visits_budget j x).1)

/-- Exact low-level Green payment, uniform over all signed odd offsets. -/
theorem integral_lowVisits_le (C : ℕ) (x : OddOffset) :
    (∫ W, lowVisits C x W ∂clockTapeLaw) ≤ 2 * ((C : ℝ) + 1) := by
  unfold lowVisits
  rw [integral_finsetSum _ (fun j _ => (completed_level_visits_budget j x).1)]
  calc
    _ ≤ ∑ _j ∈ Finset.range (C + 1), (2 : ℝ) :=
      Finset.sum_le_sum (fun j _ => (completed_level_visits_budget j x).2)
    _ = 2 * ((C : ℝ) + 1) := by simp; ring

theorem lowVisits_raw_sum (C : ℕ) (x : OddOffset) (W : Tape) :
    lowVisits C x W =
      ∑ r ∈ Finset.range (firstReturn (x, W) - 1),
        ∑ j ∈ Finset.range (C + 1),
          canonicalVisitReward (2 * j + 1) (rawFutureState x (r + 1) W) := by
  simp only [lowVisits, completedReward, departedReward, pathCount_eq_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r hr
  rw [excursionState_before_firstReturn x W r (by
    have := Finset.mem_range.mp hr
    omega)]

/-- The finite level sum is exactly the actual low odd-epoch indicator. -/
theorem low_epoch_indicator (C : ℕ) (p : State) :
    (∑ j ∈ Finset.range (C + 1), canonicalVisitReward (2 * j + 1) p) =
      if integerEpoch p ∧ (p.level - 1) / 2 ≤ C then (1 : ℝ) else 0 := by
  by_cases he : integerEpoch p
  · obtain ⟨hs, hd⟩ := (integerEpoch_iff p).1 he
    let J := (p.level - 1) / 2
    change (∑ j ∈ Finset.range (C + 1), canonicalVisitReward (2 * j + 1) p) =
      if integerEpoch p ∧ J ≤ C then (1 : ℝ) else 0
    have hlevel : p.level = 2 * J + 1 := by dsimp [J]; omega
    by_cases hJ : J ≤ C
    · have hm : J ∈ Finset.range (C + 1) := Finset.mem_range.2 (by omega)
      rw [Finset.sum_eq_single J]
      · rw [canonicalVisitReward, ite_eq_left ⟨hlevel, hd⟩, ite_eq_left ⟨he, hJ⟩]
      · intro j _ hj
        have hne : p.level ≠ 2 * j + 1 := by omega
        simp [canonicalVisitReward, hne]
      · intro hn
        exact (hn hm).elim
    · have hnone : ∀ j ∈ Finset.range (C + 1), p.level ≠ 2 * j + 1 := by
        intro j hj
        have := Finset.mem_range.mp hj
        omega
      rw [Finset.sum_eq_zero (fun j hj => by simp [canonicalVisitReward, hnone j hj])]
      simp [he, hJ]
  · have hnone : ∀ j, ¬(p.level = 2 * j + 1 ∧ p.offset % 2 ≠ 0) := by
      intro j hj
      apply he
      apply (integerEpoch_iff p).2
      exact ⟨by omega, hj.2⟩
    simp only [he, false_and, ite_false]
    exact Finset.sum_eq_zero (fun j _ => by
      simp only [canonicalVisitReward, hnone j, ite_false])

theorem lowVisits_actual_epochs (C : ℕ) (x : OddOffset) (W : Tape) :
    lowVisits C x W =
      ∑ r ∈ Finset.range (firstReturn (x, W) - 1),
        if integerEpoch (rawFutureState x (r + 1) W) ∧
          ((rawFutureState x (r + 1) W).level - 1) / 2 ≤ C then (1 : ℝ) else 0 := by
  rw [lowVisits_raw_sum]
  simp only [low_epoch_indicator]

/-- The moving lifetime may depend on the entire tape. Markov is applied to
the complete nonnegative visit count, never to a survival-conditioned law. -/
theorem lowVisits_relative_payment (C : ℕ) (x : OddOffset) (V : Tape → ℕ)
    {eps : ℝ} (heps : 0 < eps) (n : ℕ) (hn : 0 < n) :
    clockTapeLaw.real {W | n ≤ V W ∧ eps * ((V W : ℝ) + 1) < lowVisits C x W} ≤
      2 * ((C : ℝ) + 1) / (eps * (n : ℝ)) := by
  have ht : 0 < eps * (n : ℝ) := mul_pos heps (by exact_mod_cast hn)
  have hsub : {W | n ≤ V W ∧ eps * ((V W : ℝ) + 1) < lowVisits C x W} ⊆
      {W | eps * (n : ℝ) ≤ lowVisits C x W} := by
    intro W hW
    have hnv : (n : ℝ) ≤ V W := by exact_mod_cast hW.1
    have hm := mul_le_mul_of_nonneg_left
      (show (n : ℝ) ≤ (V W : ℝ) + 1 by linarith) heps.le
    exact hm.trans hW.2.le
  have hmark := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ (lowVisits_nonneg C x)) (integrable_lowVisits C x) (eps * (n : ℝ))
  have hmass := measureReal_mono (μ := clockTapeLaw) hsub (measure_ne_top _ _)
  apply (le_div_iff₀ ht).2
  have hm := mul_le_mul_of_nonneg_left hmass ht.le
  nlinarith [integral_lowVisits_le C x]

/-- Interior centered prefix used by Lemma W. J=0 is charged separately. -/
def centeredPrefix (f : ℕ → ℝ) (a : ℝ) (J : ℕ) : ℝ :=
  ∑ j ∈ Finset.range J, (f (j + 1) - a)

theorem centeredPrefix_succ (f : ℕ → ℝ) (a : ℝ) (J : ℕ) :
    centeredPrefix f a (J + 1) = centeredPrefix f a J + f (J + 1) - a := by
  rw [centeredPrefix, Finset.sum_range_succ]
  simp only [centeredPrefix]
  ring

/-- Source corrector normalized to vanish at both the killed boundary and
the initial ordinary epoch. -/
def levelCorrector (f : ℕ → ℝ) (a : ℝ) : ℕ → ℝ
  | 0 => 0
  | J + 1 => levelCorrector f a J + 4 * centeredPrefix f a J

theorem levelCorrector_zero (f : ℕ → ℝ) (a : ℝ) : levelCorrector f a 0 = 0 := rfl

theorem levelCorrector_one (f : ℕ → ℝ) (a : ℝ) : levelCorrector f a 1 = 0 := by
  simp [levelCorrector, centeredPrefix]

theorem levelCorrector_laplacian (f : ℕ → ℝ) (a : ℝ) (J : ℕ) :
    levelCorrector f a J / 4 + levelCorrector f a (J + 1) / 2 +
      levelCorrector f a (J + 2) / 4 = levelCorrector f a (J + 1) + f (J + 1) - a := by
  change _ + _ + levelCorrector f a ((J + 1) + 1) / 4 = _
  simp only [levelCorrector]
  rw [centeredPrefix_succ]
  ring

def rawCorrector (f : ℕ → ℝ) (a : ℝ) (p : State) : ℝ :=
  waitingValue (levelCorrector f a) p

def interiorReward (f : ℕ → ℝ) (a : ℝ) (p : State) : ℝ :=
  if integerEpoch p ∧ 1 < p.level then f ((p.level - 1) / 2) - a else 0

/-- Actual raw Poisson drift: every holding and intervening even direction
has zero drift; interior odd epochs have exactly the centered reward. -/
theorem rawCorrector_drift (f : ℕ → ℝ) (a : ℝ) (p : State) :
    Binary.avg excursionStep (rawCorrector f a) p =
      rawCorrector f a p + interiorReward f a p := by
  by_cases hp : p.level = 0
  · simp [Binary.avg, excursionStep, hp, rawCorrector, waitingValue, interiorReward]
  · have hstep : Binary.avg excursionStep (rawCorrector f a) p =
        Binary.avg advance (waitingValue (levelCorrector f a)) p := by
      simp [Binary.avg, excursionStep, hp, rawCorrector]
    rw [hstep]
    by_cases he : integerEpoch p
    · obtain ⟨hs, hd⟩ := (integerEpoch_iff p).1 he
      obtain ⟨J, hJ⟩ : ∃ J : ℕ, p.level = 2 * J + 1 :=
        ⟨(p.level - 1) / 2, by omega⟩
      have hform : p = ⟨2 * J + 1, p.offset⟩ := by
        cases p
        simp only [State.mk.injEq]
        exact ⟨hJ, trivial⟩
      cases J with
      | zero =>
        rw [hform, actual_boundary_row _ _ hd]
        simp [rawCorrector, waitingValue, levelCorrector_zero, levelCorrector_one,
          interiorReward]
      | succ J =>
        rw [hform, actual_interior_row _ J _ hd]
        rw [levelCorrector_laplacian]
        have hE : integerEpoch (⟨2 * (J + 1) + 1, p.offset⟩ : State) := by
          apply (integerEpoch_iff _).2
          constructor
          · change (2 * (J + 1) + 1) % 2 = 1
            omega
          · exact hd
        have hlev : 1 < 2 * (J + 1) + 1 := by omega
        have hchart : (2 * (J + 1) + 1 - 1) / 2 = J + 1 := by omega
        simp only [rawCorrector, waitingValue_odd, interiorReward, hE, hlev,
          and_self, ite_true, hchart]
        ring
    · rw [waitingValue_harmonic _ p (not_or.mpr ⟨hp, he⟩)]
      simp [rawCorrector, interiorReward, he]

/-- Horizontal holding bits contribute identically zero compensated noise. -/
theorem rawCorrector_holding (f : ℕ → ℝ) (a : ℝ) (p : State)
    (hd : p.offset % 2 = 0) (b : Bool) :
    rawCorrector f a (excursionStep p b) = rawCorrector f a p := by
  by_cases hp : p.level = 0
  · simp [excursionStep, hp]
  · simp only [excursionStep, hp, ite_false, rawCorrector]
    exact waitingValue_level _ _ _ (Holding.advance_level_even hd b)

def correctedStep (f : ℕ → ℝ) (a : ℝ) (c : State × ℝ) (b : Bool) : State × ℝ :=
  (excursionStep c.1 b, c.2 + interiorReward f a c.1)

def correctedValue (f : ℕ → ℝ) (a : ℝ) (c : State × ℝ) : ℝ :=
  rawCorrector f a c.1 - c.2

/-- The compensated reward is harmonic under the literal fair raw kernel. -/
theorem correctedValue_harmonic (f : ℕ → ℝ) (a : ℝ) (c : State × ℝ) :
    Binary.avg (correctedStep f a) (correctedValue f a) c = correctedValue f a c := by
  have h := rawCorrector_drift f a c.1
  simp only [Binary.avg, correctedStep, correctedValue] at *
  linarith

theorem driverRun_corrected (f : ℕ → ℝ) (a : ℝ) (N : ℕ)
    (p : State) (u : ℝ) (Z : Tape) :
    driverRun (correctedStep f a) N (p, u) Z =
      (excursionState N p Z, u + pathCount (interiorReward f a) N p Z) := by
  induction N generalizing p u Z with
  | zero => simp [driverRun, excursionState, pathCount]
  | succ N ih =>
    simp only [driverRun, correctedStep, ih, excursionState, pathCount]
    congr 1
    ring

/-- Actual raw martingale, including holdings and the killing direction.
Its finite-time integrability follows from the finite fair prefix law. -/
theorem rawCorrector_martingale (f : ℕ → ℝ) (a : ℝ) (p : State) :
    Martingale (fun N Z => rawCorrector f a (excursionState N p Z) -
      pathCount (interiorReward f a) N p Z) clockFiltration clockTapeLaw := by
  have h := N04StoppedClockMartingale.driver_harmonic_martingale
    (correctedStep f a) (p, 0) (correctedValue f a) (correctedValue_harmonic f a)
  simpa only [driverRun_corrected, correctedValue, zero_add] using h

/-- At genuine first return the potential is zero, so the entire interior
centered profile sum equals minus the actual compensated martingale. -/
theorem completedCorrector_identity (f : ℕ → ℝ) (a : ℝ)
    (x : OddOffset) (W : Tape) (hW : returns x W) :
    correctedValue f a (driverRun (correctedStep f a)
      (firstReturn (x, W) - 1) (start x W, 0) (shift 1 W)) =
        -completedReward (interiorReward f a) x W := by
  rw [driverRun_corrected]
  have hz := at_firstReturn_zero x W hW
  simp [correctedValue, rawCorrector, waitingValue, hz, completedReward, departedReward]

end
end Collatz.N04ValuationTailControl
