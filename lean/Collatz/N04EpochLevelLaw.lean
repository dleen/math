import Collatz.N04ConsecutiveEpochLaw

/-! Identification of the actual finite first-return endpoint with chronological
epoch cuts. The raw cap and the initial epoch exclusion agree exactly. -/

namespace Collatz.N04EpochLevelLaw

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter
open Collatz.ShortcutPair Collatz.N04ClockMartingale Collatz.N04StoppedFreshTape
open Collatz.N04ExcursionProcess Collatz.N04EpochExtraction Collatz.N04EpochRestartLaw
open Collatz.N04EpochSuccessorCuts Collatz.N04EpochTransition Collatz.N04ConsecutiveEpochLaw
open scoped ENNReal BigOperators Topology Classical

local instance levelLawMeasurableState : MeasurableSpace State := ⊤

def epochIndex (p : State) : ℕ := (p.level - 1) / 2

theorem epoch_positive (p : State) (hp : integerEpoch p) : 0 < p.level := by
  have h := ((integerEpoch_iff p).mp hp).1
  omega

theorem epoch_false_at_zero (p : State) (hp : p.level = 0) : ¬integerEpoch p := by
  intro he
  have h := epoch_positive p he
  omega

theorem epochCount_one (p : State) (Z : Tape) : epochCount 1 p Z = epochIndicator p := by
  simp only [epochCount, Finset.sum_range_one, excursionState_zero]

theorem first_step_cut_shift (p : State) (v k : ℕ) (Z : Tape) (hp : 0 < p.level) :
    Z ∈ epochCut p (epochIndicator p + v) (k + 1) ↔
      shift 1 Z ∈ epochCut (advance p (Z 0)) v k := by
  change (integerEpoch (excursionState (k + 1) p Z) ∧
    epochCount (k + 1) p Z = epochIndicator p + v) ↔
    (integerEpoch (excursionState k (advance p (Z 0)) (shift 1 Z)) ∧
      epochCount k (advance p (Z 0)) (shift 1 Z) = v)
  rw [show k + 1 = 1 + k by omega, excursionState_add, epochCount_add, epochCount_one]
  have hs : excursionState 1 p Z = advance p (Z 0) := by
    simp only [excursionState, excursionStep, Nat.ne_of_gt hp, ite_false]
  rw [hs]
  change (integerEpoch (excursionState k (advance p (Z 0)) (shift 1 Z)) ∧
    epochIndicator p + epochCount k (advance p (Z 0)) (shift 1 Z) = epochIndicator p + v) ↔ _
  simp only [Nat.add_left_cancel_iff]

def firstCutValue (f : ℕ → ℝ) (p : State) (k : ℕ) (Z : Tape) : ℝ :=
  (epochCut p 0 k).indicator (fun W => f (epochIndex (excursionState k p W))) Z

def positiveCutValue (f : ℕ → ℝ) (p : State) (k : ℕ) (Z : Tape) : ℝ :=
  (epochCut p 1 (k + 1)).indicator
    (fun W => f (epochIndex (excursionState (k + 1) p W))) Z

theorem firstCutValue_zero (f : ℕ → ℝ) (p : State) (Z : Tape) :
    firstCutValue f p 0 Z = endpointValue f p := by
  by_cases hp : integerEpoch p
  · have hp0 : p.level ≠ 0 := Nat.ne_of_gt (epoch_positive p hp)
    simp [firstCutValue, epochCut, endpointValue, epochIndex, hp, hp0]
  · simp [firstCutValue, epochCut, endpointValue, epochIndex, hp]

theorem firstCutValue_succ_of_stop (f : ℕ → ℝ) (p : State) (k : ℕ) (Z : Tape)
    (hp : EpochStop p) : firstCutValue f p (k + 1) Z = 0 := by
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

theorem firstCutValue_succ_of_continue (f : ℕ → ℝ) (p : State) (k : ℕ) (Z : Tape)
    (hp : ¬EpochStop p) :
    firstCutValue f p (k + 1) Z = firstCutValue f (advance p (Z 0)) k (shift 1 Z) := by
  have hp0 : 0 < p.level := Nat.pos_of_ne_zero (fun h => hp (Or.inl h))
  have hpe : ¬integerEpoch p := fun h => hp (Or.inr h)
  have hc := first_step_cut_shift p 0 k Z hp0
  rw [show epochIndicator p = 0 from ite_eq_right hpe, Nat.zero_add] at hc
  by_cases hz : Z ∈ epochCut p 0 (k + 1)
  · have hs := hc.mp hz
    rw [firstCutValue, Set.indicator_of_mem hz, firstCutValue, Set.indicator_of_mem hs]
    have he : excursionState (k + 1) p Z =
        excursionState k (advance p (Z 0)) (shift 1 Z) := by
      rw [excursionState]
      simp only [excursionStep, Nat.ne_of_gt hp0, ite_false]
    rw [he]
  · have hs := fun h => hz (hc.mpr h)
    rw [firstCutValue, Set.indicator_of_notMem hz, firstCutValue, Set.indicator_of_notMem hs]

/-- Exact finite first-arrival trace, valid even at the killed boundary. -/
theorem stoppedEndpoint_eq_first_cut_sum (f : ℕ → ℝ) (H : ℕ) (p : State) (Z : Tape) :
    stoppedEndpoint f H p Z = ∑ k ∈ Finset.range (H + 1), firstCutValue f p k Z := by
  induction H generalizing p Z with
  | zero => simpa only [Nat.zero_add, Finset.sum_range_one, stoppedEndpoint] using
      (firstCutValue_zero f p Z).symm
  | succ H ih =>
      rw [Finset.sum_range_succ']
      by_cases hp : EpochStop p
      · rw [stoppedEndpoint, ite_eq_left hp]
        simp_rw [firstCutValue_succ_of_stop f p _ Z hp]
        simp only [Finset.sum_const_zero, zero_add, firstCutValue_zero]
      · rw [stoppedEndpoint, ite_eq_right hp, ih]
        simp_rw [firstCutValue_succ_of_continue f p _ Z hp]
        have hz : firstCutValue f p 0 Z = 0 := by
          rw [firstCutValue_zero]
          have hp0 : p.level ≠ 0 := fun h => hp (Or.inl h)
          have hpe : ¬integerEpoch p := fun h => hp (Or.inr h)
          simp only [endpointValue, hp0, ite_false, hpe]
        rw [hz, add_zero]

theorem positiveCutValue_shift (f : ℕ → ℝ) (p : State) (k : ℕ) (Z : Tape)
    (hp : integerEpoch p) :
    positiveCutValue f p k Z = firstCutValue f (advance p (Z 0)) k (shift 1 Z) := by
  have hc := first_step_cut_shift p 0 k Z (epoch_positive p hp)
  rw [show epochIndicator p = 1 from ite_eq_left hp, Nat.add_zero] at hc
  by_cases hz : Z ∈ epochCut p 1 (k + 1)
  · rw [positiveCutValue, Set.indicator_of_mem hz, firstCutValue,
      Set.indicator_of_mem (hc.mp hz)]
    have he : excursionState (k + 1) p Z =
        excursionState k (advance p (Z 0)) (shift 1 Z) := by
      rw [excursionState]
      simp only [excursionStep, Nat.ne_of_gt (epoch_positive p hp), ite_false]
    rw [he]
  · rw [positiveCutValue, Set.indicator_of_notMem hz, firstCutValue,
      Set.indicator_of_notMem (fun h => hz (hc.mpr h))]

/-- The original finite endpoint observer has exactly the same raw cap and
first-positive epoch index as the chronological cut sum. -/
theorem nextEndpoint_eq_positive_cut_sum (f : ℕ → ℝ) (H : ℕ) (p : State) (Z : Tape)
    (hp : integerEpoch p) :
    nextEndpoint f H p Z = ∑ k ∈ Finset.range (H + 1), positiveCutValue f p k Z := by
  rw [nextEndpoint, stoppedEndpoint_eq_first_cut_sum]
  apply Finset.sum_congr rfl
  intro k _
  exact (positiveCutValue_shift f p k Z hp).symm

theorem stoppedEndpoint_nonneg {f : ℕ → ℝ} (hf : ∀ j, 0 ≤ f j)
    (H : ℕ) (p : State) (Z : Tape) : 0 ≤ stoppedEndpoint f H p Z := by
  induction H generalizing p Z with
  | zero =>
      unfold stoppedEndpoint endpointValue
      split_ifs <;> first | exact hf _ | exact le_rfl
  | succ H ih =>
      rw [stoppedEndpoint]
      split_ifs
      · unfold endpointValue
        split_ifs <;> first | exact hf _ | exact le_rfl
      · exact ih _ _

theorem measurable_nextEndpoint (f : ℕ → ℝ) (H : ℕ) (p : State) :
    Measurable (nextEndpoint f H p) := by
  have heq : nextEndpoint f H p = fun Z => if Z 0 = true then
      stoppedEndpoint f H (advance p true) (shift 1 Z) else
        stoppedEndpoint f H (advance p false) (shift 1 Z) := by
    funext Z
    cases h : Z 0 <;> simp [nextEndpoint, h]
  rw [heq]
  exact Measurable.ite (measurableSet_bitEvent true)
    ((measurable_stoppedEndpoint f H (advance p true)).comp (measurable_shift 1))
    ((measurable_stoppedEndpoint f H (advance p false)).comp (measurable_shift 1))

theorem integrable_nextEndpoint {f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ j, |f j| ≤ B) (H : ℕ) (p : State) : Integrable (nextEndpoint f H p) clockTapeLaw := by
  apply Integrable.of_bound (measurable_nextEndpoint f H p).aestronglyMeasurable B
  exact Eventually.of_forall (fun Z => by
    rw [Real.norm_eq_abs]
    exact stoppedEndpoint_abs_le hB hf H (advance p (Z 0)) (shift 1 Z))

/-- Exact expectation/cut identity for nonnegative bounded real tests. -/
theorem finite_positive_cut_reward_eq {f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ j, |f j| ≤ B) (hnonneg : ∀ j, 0 ≤ f j) (H : ℕ) (p : State)
    (hp : integerEpoch p) :
    (∑ k ∈ Finset.range (H + 1), cutReward p 1 (k + 1)
      (fun q => ENNReal.ofReal (f (epochIndex q)))) =
        ENNReal.ofReal (finiteNextEpoch f H p) := by
  have hpoint (Z : Tape) : ENNReal.ofReal (nextEndpoint f H p Z) =
      ∑ k ∈ Finset.range (H + 1), (epochCut p 1 (k + 1)).indicator
        (fun W => ENNReal.ofReal (f (epochIndex (excursionState (k + 1) p W)))) Z := by
    rw [nextEndpoint_eq_positive_cut_sum f H p Z hp,
      ENNReal.ofReal_sum_of_nonneg (fun k _ => by
        by_cases hz : Z ∈ epochCut p 1 (k + 1)
        · simpa only [positiveCutValue, Set.indicator_of_mem hz] using hnonneg
            (epochIndex (excursionState (k + 1) p Z))
        · simp only [positiveCutValue, Set.indicator_of_notMem hz, le_refl])]
    apply Finset.sum_congr rfl
    intro k _
    by_cases hz : Z ∈ epochCut p 1 (k + 1)
    · simp only [positiveCutValue, Set.indicator_of_mem hz]
    · simp only [positiveCutValue, Set.indicator_of_notMem hz, ENNReal.ofReal_zero]
  have hm (k : ℕ) : Measurable ((epochCut p 1 (k + 1)).indicator
      (fun W => ENNReal.ofReal (f (epochIndex (excursionState (k + 1) p W))))) :=
    ((measurable_from_top (f := fun q => ENNReal.ofReal (f (epochIndex q)))).comp
      (measurable_excursionState (k + 1) p)).indicator (measurableSet_epochCut p 1 (k + 1))
  calc
    _ = ∫⁻ Z, ENNReal.ofReal (nextEndpoint f H p Z) ∂clockTapeLaw := by
      simp_rw [hpoint]
      rw [lintegral_finsetSum (Finset.range (H + 1)) (fun k _ => hm k)]
      apply Finset.sum_congr rfl
      intro k _
      exact (lintegral_indicator (measurableSet_epochCut p 1 (k + 1))
        (fun W => ENNReal.ofReal (f (epochIndex (excursionState (k + 1) p W))))).symm
    _ = ENNReal.ofReal (∫ Z, nextEndpoint f H p Z ∂clockTapeLaw) :=
      (ofReal_integral_eq_lintegral_ofReal (integrable_nextEndpoint hB hf H p)
        (Eventually.of_forall (fun Z => stoppedEndpoint_nonneg hnonneg H
          (advance p (Z 0)) (shift 1 Z)))).symm
    _ = ENNReal.ofReal (finiteNextEpoch f H p) := by rw [integral_nextEndpoint hB hf]

/-- The extracted actual first-positive epoch law is the monotone limit of
the very same finite endpoint observer. -/
theorem actual_point_level_reward {f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ j, |f j| ≤ B) (hnonneg : ∀ j, 0 ≤ f j) (p : State) (hp : integerEpoch p) :
    (∫⁻ q, ENNReal.ofReal (f (epochIndex q)) ∂epochStateLaw p 1) =
      ENNReal.ofReal (Binary.avg advance (waitingValue f) p) := by
  let a (k : ℕ) := cutReward p 1 (k + 1) (fun q => ENNReal.ofReal (f (epochIndex q)))
  have hsum := (CompleteLattice.summable (f := a)).tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)
  have hrow := ENNReal.tendsto_ofReal (finiteNextEpoch_tendsto_waiting_average hB hf p)
  have hsame : Tendsto (fun H => ∑ k ∈ Finset.range (H + 1), a k) atTop
      (𝓝 (ENNReal.ofReal (Binary.avg advance (waitingValue f) p))) := by
    exact hrow.congr' (Eventually.of_forall (fun H =>
      (finite_positive_cut_reward_eq hB hf hnonneg H p hp).symm))
  have heq := tendsto_nhds_unique hsum hsame
  rw [← first_positive_reward_sum]
  exact heq

/-- Every extracted epoch law is supported on the actual integer section;
this does not assume arrival mass one. -/
theorem epochStateLaw_ae_epoch (p : State) (v : ℕ) :
    ∀ᵐ q ∂epochStateLaw p v, integerEpoch q := by
  rw [epochStateLaw_eq_sum, Measure.ae_sum_iff]
  intro n
  apply (ae_map_iff (measurable_excursionState n p).aemeasurable
    (show MeasurableSet {q : State | integerEpoch q} from trivial)).mpr
  filter_upwards [self_mem_ae_restrict (μ := clockTapeLaw) (measurableSet_epochCut p v n)] with Z hZ
  exact hZ.1

/-- Explicit killed level measure, identified below with the actual process. -/
def levelRowMeasure : ℕ → Measure ℕ
  | 0 => (4 : ℝ≥0∞)⁻¹ • Measure.dirac 0 + (4 : ℝ≥0∞)⁻¹ • Measure.dirac 1
  | j + 1 => (4 : ℝ≥0∞)⁻¹ • Measure.dirac j +
      (2 : ℝ≥0∞)⁻¹ • Measure.dirac (j + 1) + (4 : ℝ≥0∞)⁻¹ • Measure.dirac (j + 2)

def levelRowENN (g : ℕ → ℝ≥0∞) : ℕ → ℝ≥0∞
  | 0 => (4 : ℝ≥0∞)⁻¹ * g 0 + (4 : ℝ≥0∞)⁻¹ * g 1
  | j + 1 => (4 : ℝ≥0∞)⁻¹ * g j + (2 : ℝ≥0∞)⁻¹ * g (j + 1) +
      (4 : ℝ≥0∞)⁻¹ * g (j + 2)

theorem actual_point_level_set (p : State) (hp : integerEpoch p) (A : Set ℕ)
    (hA : MeasurableSet A) :
    Measure.map epochIndex (epochStateLaw p 1) A =
      ENNReal.ofReal (Binary.avg advance (waitingValue (A.indicator (fun _ => 1))) p) := by
  let f : ℕ → ℝ := A.indicator (fun _ => 1)
  have hnonneg (j : ℕ) : 0 ≤ f j := by
    by_cases hj : j ∈ A <;> simp [f, hj]
  have hbound (j : ℕ) : |f j| ≤ 1 := by
    by_cases hj : j ∈ A <;> simp [f, hj]
  have hpoint := actual_point_level_reward (by norm_num : (0 : ℝ) ≤ 1)
    hbound hnonneg p hp
  have heq : (fun q => ENNReal.ofReal (f (epochIndex q))) =
      (epochIndex ⁻¹' A).indicator (fun _ : State => (1 : ℝ≥0∞)) := by
    funext q
    by_cases hq : epochIndex q ∈ A
    · simp [f, hq]
    · simp [f, hq]
  rw [heq, lintegral_indicator_const
    (hA.preimage (measurable_from_top (f := epochIndex))), one_mul] at hpoint
  rw [Measure.map_apply (measurable_from_top (f := epochIndex)) hA]
  exact hpoint

/-- The interior row is the literal extracted first-return level law. -/
theorem actual_point_level_interior (j : ℕ) (D : ℤ) (hD : D % 2 ≠ 0) :
    Measure.map epochIndex (epochStateLaw ⟨2 * (j + 1) + 1, D⟩ 1) =
      levelRowMeasure (j + 1) := by
  apply Measure.ext
  intro A hA
  have hp : integerEpoch ⟨2 * (j + 1) + 1, D⟩ :=
    (integerEpoch_iff _).mpr ⟨by change (2 * (j + 1) + 1) % 2 = 1; omega, hD⟩
  rw [actual_point_level_set _ hp A hA, actual_interior_row _ j D hD]
  have hf (i : ℕ) : 0 ≤ (A.indicator (fun _ => (1 : ℝ))) i := by
    by_cases hi : i ∈ A <;> simp [hi]
  have hfj := hf j
  have hfj1 := hf (j + 1)
  have hfj2 := hf (j + 2)
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.ofReal_div_of_pos (by norm_num)]
  by_cases h0 : j ∈ A <;> by_cases h1 : j + 1 ∈ A <;> by_cases h2 : j + 2 ∈ A <;>
    simp [levelRowMeasure, smul_eq_mul,
      div_eq_mul_inv, mul_comm,
      Set.indicator, h0, h1, h2]

/-- The missing boundary half is actual killing, without a refreshed law. -/
theorem actual_point_level_boundary (D : ℤ) (hD : D % 2 ≠ 0) :
    Measure.map epochIndex (epochStateLaw ⟨1, D⟩ 1) = levelRowMeasure 0 := by
  apply Measure.ext
  intro A hA
  have hp : integerEpoch ⟨1, D⟩ :=
    (integerEpoch_iff _).mpr ⟨by change (1 : ℕ) % 2 = 1; decide, hD⟩
  rw [actual_point_level_set _ hp A hA, actual_boundary_row _ D hD]
  have hf (i : ℕ) : 0 ≤ (A.indicator (fun _ => (1 : ℝ))) i := by
    by_cases hi : i ∈ A <;> simp [hi]
  have hf0 := hf 0
  have hf1 := hf 1
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_div_of_pos (by norm_num),
    ENNReal.ofReal_div_of_pos (by norm_num)]
  by_cases h0 : 0 ∈ A <;> by_cases h1 : 1 ∈ A <;>
    simp [levelRowMeasure, smul_eq_mul,
      div_eq_mul_inv, mul_comm,
      Set.indicator, h0, h1]

theorem actual_point_level_measure (p : State) (hp : integerEpoch p) :
    Measure.map epochIndex (epochStateLaw p 1) = levelRowMeasure (epochIndex p) := by
  obtain ⟨hs, hD⟩ := (integerEpoch_iff p).mp hp
  cases p with
  | mk s D =>
      change s % 2 = 1 at hs
      change D % 2 ≠ 0 at hD
      obtain ⟨j, hj⟩ : ∃ j : ℕ, s = 2 * j + 1 := ⟨s / 2, by omega⟩
      subst s
      by_cases hj0 : j = 0
      · subst j
        simpa [epochIndex] using actual_point_level_boundary D hD
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj0
        have hi : epochIndex ⟨2 * (k + 1) + 1, D⟩ = k + 1 := by
          change (2 * (k + 1) + 1 - 1) / 2 = k + 1
          omega
        rw [hi]
        exact actual_point_level_interior k D hD

theorem lintegral_levelRowMeasure (g : ℕ → ℝ≥0∞) (j : ℕ) :
    (∫⁻ k, g k ∂levelRowMeasure j) = levelRowENN g j := by
  cases j <;> simp only [levelRowMeasure, levelRowENN, lintegral_add_measure,
    lintegral_smul_measure, lintegral_dirac, smul_eq_mul]

/-- Arbitrary nonnegative tests follow from the finite-support actual measure
identity. No uniform-integrability or bounded-test hypothesis is needed here. -/
theorem actual_point_level_row (p : State) (hp : integerEpoch p) (g : ℕ → ℝ≥0∞) :
    (∫⁻ y, g (epochIndex y) ∂epochStateLaw p 1) = levelRowENN g (epochIndex p) := by
  rw [← lintegral_map (measurable_of_countable g) (measurable_from_top (f := epochIndex)),
    actual_point_level_measure p hp, lintegral_levelRowMeasure]

/-- Actual consecutive epoch level recurrence with the literal killed row. -/
theorem actual_consecutive_level_row (p : State) (v : ℕ) (g : ℕ → ℝ≥0∞) :
    (∫⁻ y, g (epochIndex y) ∂epochStateLaw p (v + 1)) =
      ∫⁻ q, levelRowENN g (epochIndex q) ∂epochStateLaw p v := by
  rw [actual_epoch_successor_lintegral]
  apply lintegral_congr_ae
  filter_upwards [epochStateLaw_ae_epoch p v] with q hq
  exact actual_point_level_row q hq g

theorem actual_point_level_support (p : State) (hp : integerEpoch p) :
    ∀ᵐ y ∂epochStateLaw p 1, epochIndex y ≤ epochIndex p + 1 := by
  have hs (j : ℕ) : ∀ᵐ k ∂levelRowMeasure j, k ≤ j + 1 := by
    cases j with
    | zero =>
        rw [ae_iff]
        simp [levelRowMeasure, smul_eq_mul,
          Set.indicator]
    | succ j =>
        have h0 : j ≤ (j + 1) + 1 := by omega
        have h1 : j + 1 ≤ (j + 1) + 1 := by omega
        have h2 : j + 2 ≤ (j + 1) + 1 := by omega
        rw [ae_iff]
        simp [levelRowMeasure, smul_eq_mul,
          Set.indicator, h0]
  apply (ae_map_iff (measurable_from_top (f := epochIndex)).aemeasurable
    (show MeasurableSet {k : ℕ | k ≤ epochIndex p + 1} from
      (Set.to_countable _).measurableSet)).mp
  rw [actual_point_level_measure p hp]
  exact hs (epochIndex p)

/-- A start already on the actual epoch section has literal label zero at
raw time zero; no later cut can have the same epoch label. -/
theorem epochStateLaw_initial (p : State) (hp : integerEpoch p) :
    epochStateLaw p 0 = Measure.dirac p := by
  have hcut0 : epochCut p 0 0 = Set.univ := by
    ext Z
    simp [epochCut, hp]
  have hcut (n : ℕ) : epochCut p 0 (n + 1) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro Z hz
    have hm := epochCount_mono p Z (show 1 ≤ n + 1 by omega)
    change epochCount 1 p Z ≤ epochCount (n + 1) p Z at hm
    rw [epochCount_one, show epochIndicator p = 1 from ite_eq_left hp, hz.2] at hm
    omega
  have hzero (n : ℕ) : Measure.map (excursionState (n + 1) p)
      (clockTapeLaw.restrict (epochCut p 0 (n + 1))) = 0 := by
    rw [hcut, Measure.restrict_empty]
    simp
  have hinit : Measure.map (excursionState 0 p)
      (clockTapeLaw.restrict (epochCut p 0 0)) = Measure.dirac p := by
    rw [hcut0, Measure.restrict_univ]
    change Measure.map (fun _ : Tape => p) clockTapeLaw = _
    rw [Measure.map_const, measure_univ, one_smul]
  rw [epochStateLaw_eq_sum]
  apply Measure.ext
  intro A hA
  rw [Measure.sum_apply _ hA, tsum_eq_zero_add' CompleteLattice.summable, hinit]
  simp_rw [hzero]
  simp

/-- Finite propagation of the actual killed level law from any initial epoch.
In particular a level-one epoch has J<=v at the v-th extracted epoch. -/
theorem actual_epoch_finite_speed (p : State) (hp : integerEpoch p) (v : ℕ) :
    ∀ᵐ y ∂epochStateLaw p v, epochIndex y ≤ epochIndex p + v := by
  induction v with
  | zero =>
      rw [epochStateLaw_initial p hp]
      exact (ae_dirac_iff (show MeasurableSet {y : State | epochIndex y ≤ epochIndex p + 0}
        from trivial)).mpr (by omega)
  | succ v ih =>
      rw [actual_epoch_successor_measure]
      apply Measure.ae_comp_of_ae_ae
        (show MeasurableSet {y : State | epochIndex y ≤ epochIndex p + (v + 1)} from trivial)
      filter_upwards [epochStateLaw_ae_epoch p v, ih] with q hq hidx
      change ∀ᵐ y ∂epochStateLaw q 1, epochIndex y ≤ epochIndex p + (v + 1)
      filter_upwards [actual_point_level_support q hq] with y hy
      omega

def actualLevelLaw (p : State) (v : ℕ) : Measure ℕ :=
  Measure.map epochIndex (epochStateLaw p v)

def actualLevelKernel : Kernel ℕ ℕ where
  toFun j := levelRowMeasure j
  measurable' := measurable_of_countable _

theorem actual_level_lintegral_recurrence (p : State) (v : ℕ) (g : ℕ → ℝ≥0∞) :
    (∫⁻ j, g j ∂actualLevelLaw p (v + 1)) =
      ∫⁻ j, levelRowENN g j ∂actualLevelLaw p v := by
  rw [actualLevelLaw, lintegral_map (measurable_of_countable g)
    (measurable_from_top (f := epochIndex)), actual_consecutive_level_row,
    actualLevelLaw, lintegral_map (measurable_of_countable (levelRowENN g))
      (measurable_from_top (f := epochIndex))]

/-- The literal killed level kernel is now the actual extracted marginal's
transition, with no row-law hypothesis in the statement. -/
theorem actual_level_measure_recurrence (p : State) (v : ℕ) :
    actualLevelLaw p (v + 1) = actualLevelKernel ∘ₘ actualLevelLaw p v := by
  apply Measure.ext
  intro A hA
  rw [Measure.bind_apply hA actualLevelKernel.aemeasurable]
  have h := actual_level_lintegral_recurrence p v (A.indicator (fun _ => 1))
  simp_rw [← lintegral_levelRowMeasure, lintegral_indicator_const hA, one_mul] at h
  exact h

theorem actual_level_initial (p : State) (hp : integerEpoch p) :
    actualLevelLaw p 0 = Measure.dirac (epochIndex p) := by
  rw [actualLevelLaw, epochStateLaw_initial p hp, Measure.map_dirac'
    (measurable_from_top (f := epochIndex)) p]

theorem integral_levelRowMeasure (f : ℕ → ℝ) (j : ℕ) :
    (∫ k, f k ∂levelRowMeasure j) =
      if j = 0 then f 0 / 4 + f 1 / 4 else
        f (j - 1) / 4 + f j / 2 + f (j + 1) / 4 := by
  have hi (k : ℕ) : Integrable f (Measure.dirac k) := integrable_dirac (by simp)
  cases j with
  | zero =>
      rw [levelRowMeasure, integral_add_measure
        ((hi 0).smul_measure (by norm_num)) ((hi 1).smul_measure (by norm_num)),
        integral_smul_measure, integral_smul_measure, integral_dirac, integral_dirac]
      norm_num [smul_eq_mul, div_eq_mul_inv, mul_comm]
  | succ j =>
      have h0 := (hi j).smul_measure (by norm_num : (4 : ℝ≥0∞)⁻¹ ≠ ∞)
      have h1 := (hi (j + 1)).smul_measure (by norm_num : (2 : ℝ≥0∞)⁻¹ ≠ ∞)
      have h2 := (hi (j + 2)).smul_measure (by norm_num : (4 : ℝ≥0∞)⁻¹ ≠ ∞)
      rw [levelRowMeasure, integral_add_measure (h0.add_measure h1) h2,
        integral_add_measure h0 h1, integral_smul_measure, integral_smul_measure,
        integral_smul_measure, integral_dirac, integral_dirac, integral_dirac]
      norm_num [smul_eq_mul, div_eq_mul_inv, mul_comm]

/-- The same actual point-start row for signed real level tests. Its finite
level support makes the integrals exact even without a global boundedness hypothesis. -/
theorem actual_point_level_row_real (p : State) (hp : integerEpoch p) (f : ℕ → ℝ) :
    (∫ y, f (epochIndex y) ∂epochStateLaw p 1) =
      if epochIndex p = 0 then f 0 / 4 + f 1 / 4 else
        f (epochIndex p - 1) / 4 + f (epochIndex p) / 2 + f (epochIndex p + 1) / 4 := by
  rw [← integral_map_of_stronglyMeasurable (measurable_from_top (f := epochIndex))
    (measurable_of_countable f).stronglyMeasurable,
    actual_point_level_measure p hp, integral_levelRowMeasure]

end
end Collatz.N04EpochLevelLaw
