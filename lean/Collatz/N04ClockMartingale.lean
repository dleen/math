import Collatz.N04ClockControl
import Collatz.N04MartingaleMaximal
import Collatz.N04StoppedFreshTape

/-!
# Finite-horizon martingales of actual stopped holding counts

These are Doob martingales of the literal integer clock on the fair IID tape.
The integer kernel retains the boundary swap; the positive excursion is
stopped on its first level-zero arrival, so later coasts are excluded.
The departure step is added explicitly to the physical clock.

The second-moment estimate here is a finite-horizon bound. It does not claim
the linear epoch variance estimates or the joint relative little-o estimate
of composition section 5. Those require the entry-clock holding moments and
the fixed-cylinder-to-untruncated-observer error payments.
-/

namespace Collatz.N04ClockMartingale

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter
open Collatz.ShortcutPair Collatz.N04FreshTape Collatz.N04StoppedFreshTape
open Collatz.N04MartingaleTools
open scoped BigOperators NNReal ENNReal

abbrev Tape := ℕ → Bool

def fairBitPMF : PMF Bool :=
  PMF.ofFintype (fun _ : Bool => (2 : ℝ≥0∞)⁻¹) (by simp [ENNReal.mul_inv_cancel])

def fairBitLaw : Measure Bool := fairBitPMF.toMeasure

theorem fairBitLaw_singleton (b : Bool) : fairBitLaw {b} = (2 : ℝ≥0∞)⁻¹ := by
  rw [fairBitLaw, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
  rfl

instance fairBitLaw_probability : IsProbabilityMeasure fairBitLaw := by
  unfold fairBitLaw
  infer_instance

def clockTapeLaw : Measure Tape := Measure.infinitePi (fun _ : ℕ => fairBitLaw)

instance clockTapeLaw_probability : IsProbabilityMeasure clockTapeLaw := by
  unfold clockTapeLaw
  infer_instance

/-- Natural past filtration, exposing precisely the first `n` driver bits. -/
def clockFiltration : Filtration ℕ (inferInstance : MeasurableSpace Tape) where
  seq n := tapeSigma {i | i < n}
  mono' := by
    intro n m hnm
    apply iSup₂_le
    intro i hi
    change i < n at hi
    exact le_iSup₂_of_le i (hi.trans_le hnm) le_rfl
  le' := by
    intro n
    apply iSup₂_le
    intro i _
    exact (measurable_pi_apply i).comap_le

/-- A positive excursion is frozen upon its level-zero arrival. -/
def excursionStep (p : State) (b : Bool) : State :=
  if p.level = 0 then p else advance p b

/-- Literal raw holding-step indicator at odd (`true`) or positive even
(`false`) level. The terminal direction step is a direction, not a holding. -/
def holdingReward (oddLevel : Bool) (p : State) : ℝ :=
  if 0 < p.level ∧ p.offset % 2 = 0 ∧
      p.level % 2 = (if oddLevel then 1 else 0) then 1 else 0

theorem holdingReward_bounds (oddLevel : Bool) (p : State) :
    0 ≤ holdingReward oddLevel p ∧ holdingReward oddLevel p ≤ 1 := by
  unfold holdingReward
  split_ifs <;> norm_num

/-- Count the first `N` actual pre-step rewards, using the chronological tape.
The same recursion also permits the full positive-step clock. -/
def pathCount (reward : State → ℝ) : ℕ → State → Tape → ℝ
  | 0, _p, _Z => 0
  | N + 1, p, Z => reward p +
      pathCount reward N (excursionStep p (Z 0)) (shift 1 Z)

theorem pathCount_nonneg_le {reward : State → ℝ}
    (hr : ∀ p, 0 ≤ reward p ∧ reward p ≤ 1) (N : ℕ) (p : State) (Z : Tape) :
    0 ≤ pathCount reward N p Z ∧ pathCount reward N p Z ≤ N := by
  induction N generalizing p Z with
  | zero => simp [pathCount]
  | succ N ih =>
    have h := ih (excursionStep p (Z 0)) (shift 1 Z)
    simp only [pathCount, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith [(hr p).1, (hr p).2]

theorem measurable_pathCount (reward : State → ℝ) (N : ℕ) (p : State) :
    Measurable (pathCount reward N p) := by
  induction N generalizing p with
  | zero => exact measurable_const
  | succ N ih =>
    have ht := (ih (excursionStep p true)).comp (measurable_shift 1)
    have hf := (ih (excursionStep p false)).comp (measurable_shift 1)
    have hset : MeasurableSet {Z : Tape | Z 0 = true} := by
      show MeasurableSet ((fun Z : Tape => Z 0) ⁻¹' ({true} : Set Bool))
      exact (measurable_pi_apply 0) (measurableSet_singleton true)
    have heq : pathCount reward (N + 1) p =
        fun Z => reward p + if Z 0 = true then
          pathCount reward N (excursionStep p true) (shift 1 Z) else
          pathCount reward N (excursionStep p false) (shift 1 Z) := by
      funext Z
      cases hb : Z 0 <;> simp [pathCount, hb]
    rw [heq]
    exact measurable_const.add (Measurable.ite hset ht hf)

theorem integrable_pathCount {reward : State → ℝ}
    (hr : ∀ p, 0 ≤ reward p ∧ reward p ≤ 1) (N : ℕ) (p : State) :
    Integrable (pathCount reward N p) clockTapeLaw := by
  apply Integrable.of_bound (measurable_pathCount reward N p).aestronglyMeasurable (N : ℝ)
  exact Eventually.of_forall (fun Z => by
    rw [Real.norm_eq_abs, abs_of_nonneg (pathCount_nonneg_le hr N p Z).1]
    exact (pathCount_nonneg_le hr N p Z).2)

def holdingCount (oddLevel : Bool) (N : ℕ) (p : State) : Tape → ℝ :=
  pathCount (holdingReward oddLevel) N p

/-- Positive raw steps followed by the already incurred departure step.
For a post-departure start this is the physical excursion clock truncated at
`N` positive raw observations, with later level-zero coasts excluded. -/
def physicalClock (N : ℕ) (p : State) (Z : Tape) : ℝ :=
  1 + pathCount (fun q => if 0 < q.level then 1 else 0) N p Z

/-- The holding-count Doob martingale uses the actual terminal observable,
not a supplied martingale assumption or a supplied clock estimate. -/
def holdingDoob (oddLevel : Bool) (N : ℕ) (p : State) (j : ℕ) : Tape → ℝ :=
  clockTapeLaw[holdingCount oddLevel N p | clockFiltration j]

theorem holdingDoob_martingale (oddLevel : Bool) (N : ℕ) (p : State) :
    Martingale (holdingDoob oddLevel N p) clockFiltration clockTapeLaw :=
  martingale_condExp (holdingCount oddLevel N p) clockFiltration clockTapeLaw

theorem holdingDoob_nonneg_le (oddLevel : Bool) (N : ℕ) (p : State) (j : ℕ) :
    ∀ᵐ Z ∂clockTapeLaw, 0 ≤ holdingDoob oddLevel N p j Z ∧
      holdingDoob oddLevel N p j Z ≤ N := by
  have h0 : 0 ≤ᵐ[clockTapeLaw] holdingCount oddLevel N p :=
    Eventually.of_forall (fun Z =>
      (pathCount_nonneg_le (holdingReward_bounds oddLevel) N p Z).1)
  have h1 : holdingCount oddLevel N p ≤ᵐ[clockTapeLaw] fun _ => (N : ℝ) :=
    Eventually.of_forall (fun Z =>
      (pathCount_nonneg_le (holdingReward_bounds oddLevel) N p Z).2)
  have hlo := condExp_nonneg (m := clockFiltration j) h0
  have hhi := condExp_mono (m := clockFiltration j)
    (integrable_pathCount (holdingReward_bounds oddLevel) N p) (integrable_const (N : ℝ)) h1
  rw [condExp_const (clockFiltration.le j)] at hhi
  filter_upwards [hlo, hhi] with Z hZ0 hZ1
  exact ⟨hZ0, hZ1⟩

theorem holdingDoob_norm_le (oddLevel : Bool) (N : ℕ) (p : State) (j : ℕ) :
    ∀ᵐ Z ∂clockTapeLaw, ‖holdingDoob oddLevel N p j Z‖ ≤ N := by
  filter_upwards [holdingDoob_nonneg_le oddLevel N p j] with Z hZ
  rw [Real.norm_eq_abs, abs_of_nonneg hZ.1]
  exact hZ.2

/-- Concrete finite-horizon squared maximal bound for the actual holding
observable. This is not the infinite-epoch linear-variance estimate. -/
theorem holdingDoob_squared_maximal (oddLevel : Bool) (N : ℕ) (p : State)
    (ε : ℝ≥0) (J : ℕ) :
    (ε ^ 2) * clockTapeLaw {Z | ∃ j ≤ J,
      (ε : ℝ) ≤ |holdingDoob oddLevel N p j Z - holdingDoob oddLevel N p 0 Z|} ≤
      ENNReal.ofReal (∫ Z,
        (holdingDoob oddLevel N p J Z - holdingDoob oddLevel N p 0 Z) ^ 2
          ∂clockTapeLaw) :=
  bounded_martingale_squared_maximal (holdingDoob_martingale oddLevel N p)
    (holdingDoob_norm_le oddLevel N p) ε J

/-- The actual Doob terminal centered second moment is finite and bounded by
`N²`; no entry-offset independence is postulated. -/
theorem holdingDoob_second_moment_le (oddLevel : Bool) (N : ℕ) (p : State) (J : ℕ) :
    (∫ Z, (holdingDoob oddLevel N p J Z - holdingDoob oddLevel N p 0 Z) ^ 2
      ∂clockTapeLaw) ≤ (N : ℝ) ^ 2 := by
  have hb : ∀ᵐ Z ∂clockTapeLaw,
      (holdingDoob oddLevel N p J Z - holdingDoob oddLevel N p 0 Z) ^ 2 ≤
        (N : ℝ) ^ 2 := by
    filter_upwards [holdingDoob_nonneg_le oddLevel N p J,
      holdingDoob_nonneg_le oddLevel N p 0] with Z hJ h0
    have ha : |holdingDoob oddLevel N p J Z - holdingDoob oddLevel N p 0 Z| ≤ N := by
      rw [abs_le]
      constructor <;> linarith
    simpa only [sq_abs] using (sq_le_sq₀ (abs_nonneg _) (Nat.cast_nonneg N)).mpr ha
  have hi : Integrable (fun Z =>
      (holdingDoob oddLevel N p J Z - holdingDoob oddLevel N p 0 Z) ^ 2) clockTapeLaw := by
    have hJ : StronglyMeasurable (holdingDoob oddLevel N p J) :=
      ((holdingDoob_martingale oddLevel N p).1 J).mono (clockFiltration.le J)
    have h0 : StronglyMeasurable (holdingDoob oddLevel N p 0) :=
      ((holdingDoob_martingale oddLevel N p).1 0).mono (clockFiltration.le 0)
    apply Integrable.of_bound ((hJ.sub h0).pow 2).aestronglyMeasurable ((N : ℝ) ^ 2)
    filter_upwards [hb] with Z hZ
    change |(holdingDoob oddLevel N p J Z - holdingDoob oddLevel N p 0 Z) ^ 2| ≤ (N : ℝ) ^ 2
    rw [abs_of_nonneg (sq_nonneg _)]
    exact hZ
  calc
    _ ≤ ∫ _Z : Tape, (N : ℝ) ^ 2 ∂clockTapeLaw :=
      integral_mono_ae hi (integrable_const _) hb
    _ = _ := by simp

end
end Collatz.N04ClockMartingale
