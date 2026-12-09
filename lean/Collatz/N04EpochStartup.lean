import Collatz.N04EpochLevelLaw
import Collatz.N04ActualEpochNormalizer

/-!
# Full-mass first epochs at ordinary level one

The first epoch includes the initial odd-level holding when the offset is
even. Its level is still one, and its arrival mass is one. No offset law is
refreshed or prescribed at that arrival.
-/

namespace Collatz.N04EpochStartup

noncomputable section

open Set MeasureTheory Filter
open Collatz.ShortcutPair Collatz.N04ClockMartingale Collatz.N04StoppedFreshTape
open Collatz.N04ExcursionProcess Collatz.N04EpochRestartLaw Collatz.N04EpochExtraction
open Collatz.N04EpochTransition Collatz.N04EpochLevelLaw Collatz.N04ConsecutiveEpochLaw
open Collatz.N04ActualEpochNormalizer Collatz.N04LazyEpochNormalizer
open scoped ENNReal BigOperators Topology Classical

local instance startupMeasurableState : MeasurableSpace State := ⊤

theorem no_epoch_level_one (n : ℕ) (p : State) (Z : Tape) (hp : p.level = 1)
    (hc : epochCount n p Z = 0) : (excursionState n p Z).level = 1 := by
  induction n with
  | zero => exact hp
  | succ n ih =>
      rw [epochCount_succ] at hc
      have hprev : epochCount n p Z = 0 := by omega
      have hlevel := ih hprev
      have hnot : ¬integerEpoch (excursionState n p Z) := by
        intro he
        rw [show epochIndicator (excursionState n p Z) = 1 from ite_eq_left he] at hc
        omega
      have heven : (excursionState n p Z).offset % 2 = 0 := by
        by_contra h
        exact hnot ((integerEpoch_iff _).mpr ⟨by rw [hlevel], h⟩)
      rw [excursionState_succ_end]
      simp only [excursionStep, hlevel, Nat.one_ne_zero, ite_false]
      rw [Holding.advance_level_even heven, hlevel]

theorem first_epoch_level_one (p : State) (hp : p.level = 1) :
    ∀ᵐ q ∂epochStateLaw p 0, q.level = 1 := by
  rw [epochStateLaw_eq_sum, Measure.ae_sum_iff]
  intro n
  apply (ae_map_iff (measurable_excursionState n p).aemeasurable
    (show MeasurableSet {q : State | q.level = 1} from trivial)).mpr
  filter_upwards [self_mem_ae_restrict (μ := clockTapeLaw)
    (measurableSet_epochCut p 0 n)] with Z hZ
  exact no_epoch_level_one n p Z hp hZ.2

theorem terminal_residual_tendsto_zero {f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ j, |f j| ≤ B) (p : State) :
    Tendsto (fun H => Binary.terminal advance EpochStop H (residualValue f) p)
      atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have hlim : Tendsto (fun H => B * Binary.survival advance EpochStop H p)
      atTop (𝓝 0) := by simpa only [mul_zero] using (epoch_survival_tendsto_zero p).const_mul B
  exact squeeze_zero (fun _ => abs_nonneg _) (fun H => terminal_residual_abs_le hB hf H p) hlim

theorem terminal_endpoint_tendsto_waiting {f : ℕ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ j, |f j| ≤ B) (p : State) :
    Tendsto (fun H => Binary.terminal advance EpochStop H (endpointValue f) p)
      atTop (𝓝 (waitingValue f p)) := by
  have heq (H : ℕ) : Binary.terminal advance EpochStop H (endpointValue f) p =
      waitingValue f p - Binary.terminal advance EpochStop H (residualValue f) p := by
    have h := terminal_waitingValue f H p
    conv_lhs at h => rw [waitingValue_eq_endpoint_add_residual, terminal_add]
    linarith
  have h := (tendsto_const_nhds : Tendsto (fun _ : ℕ => waitingValue f p) atTop
    (𝓝 (waitingValue f p))).sub (terminal_residual_tendsto_zero hB hf p)
  simp only [sub_zero] at h
  exact h.congr' (Eventually.of_forall (fun H => (heq H).symm))

/-- Finite first-arrival mass is the literal stopped endpoint observer. -/
theorem finite_first_epoch_mass (H : ℕ) (p : State) :
    (∑ n ∈ Finset.range (H + 1), cutReward p 0 n (fun _ => 1)) =
      ENNReal.ofReal (Binary.terminal advance EpochStop H (endpointValue (fun _ => 1)) p) := by
  have hpoint (Z : Tape) : ENNReal.ofReal (stoppedEndpoint (fun _ => 1) H p Z) =
      ∑ n ∈ Finset.range (H + 1), (epochCut p 0 n).indicator (fun _ : Tape => (1 : ℝ≥0∞)) Z := by
    rw [stoppedEndpoint_eq_first_cut_sum,
      ENNReal.ofReal_sum_of_nonneg (fun n _ => by
        by_cases hn : Z ∈ epochCut p 0 n <;> simp [firstCutValue, hn])]
    apply Finset.sum_congr rfl
    intro n _
    by_cases hn : Z ∈ epochCut p 0 n <;> simp [firstCutValue, hn]
  have hm (n : ℕ) : Measurable ((epochCut p 0 n).indicator (fun _ : Tape => (1 : ℝ≥0∞))) :=
    measurable_const.indicator (measurableSet_epochCut p 0 n)
  have hi : Integrable (stoppedEndpoint (fun _ => 1) H p) clockTapeLaw := by
    apply Integrable.of_bound (measurable_stoppedEndpoint _ H p).aestronglyMeasurable 1
    exact Eventually.of_forall (fun Z => by
      have h := stoppedEndpoint_abs_le (f := fun _ => (1 : ℝ))
        (by norm_num : (0 : ℝ) ≤ 1) (fun _ => by norm_num) H p Z
      simpa only [Real.norm_eq_abs] using h)
  calc
    _ = ∫⁻ Z, ENNReal.ofReal (stoppedEndpoint (fun _ => 1) H p Z) ∂clockTapeLaw := by
      simp_rw [hpoint]
      rw [lintegral_finsetSum _ (fun n _ => hm n)]
      apply Finset.sum_congr rfl
      intro n _
      exact (lintegral_indicator (measurableSet_epochCut p 0 n) (fun _ : Tape => (1 : ℝ≥0∞))).symm
    _ = ENNReal.ofReal (∫ Z, stoppedEndpoint (fun _ => 1) H p Z ∂clockTapeLaw) :=
      (ofReal_integral_eq_lintegral_ofReal hi
        (Eventually.of_forall (fun Z => stoppedEndpoint_nonneg (fun _ => by norm_num) H p Z))).symm
    _ = _ := by rw [integral_stoppedEndpoint (f := fun _ => (1 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1) (fun _ => by norm_num)]

/-- Initial positive states arrive at an actual epoch with full mass. -/
theorem first_epoch_mass_one (p : State) (hp : 0 < p.level) : epochStateLaw p 0 univ = 1 := by
  let a (n : ℕ) := cutReward p 0 n (fun _ => 1)
  have hsum := (CompleteLattice.summable (f := a)).tendsto_sum_tsum_nat.comp (tendsto_add_atTop_nat 1)
  have hwait : waitingValue (fun _ => 1) p = 1 := by
    unfold waitingValue
    rw [ite_eq_right (Nat.ne_of_gt hp)]
    split_ifs <;> norm_num
  have hlim := ENNReal.tendsto_ofReal
    (terminal_endpoint_tendsto_waiting (f := fun _ => (1 : ℝ))
      (by norm_num : (0 : ℝ) ≤ 1) (fun _ => by norm_num) p)
  rw [hwait, ENNReal.ofReal_one] at hlim
  have hsame : Tendsto (fun H => ∑ n ∈ Finset.range (H + 1), a n) atTop (𝓝 1) :=
    hlim.congr' (Eventually.of_forall (fun H => (finite_first_epoch_mass H p).symm))
  have heq := tendsto_nhds_unique hsum hsame
  have hm := epochStateLaw_lintegral p 0 (fun _ => 1)
  rw [lintegral_const, one_mul] at hm
  exact hm.trans heq

theorem first_epoch_level_expectation (D : ℤ) (g : ℕ → ℝ≥0∞) :
    (∫⁻ q, g (epochIndex q) ∂epochStateLaw ⟨1, D⟩ 0) = g 0 := by
  have hlevel := first_epoch_level_one (⟨1, D⟩ : State) rfl
  have hidx : ∀ᵐ q ∂epochStateLaw ⟨1, D⟩ 0, epochIndex q = 0 := by
    filter_upwards [hlevel] with q hq
    simp [epochIndex, hq]
  calc
    _ = ∫⁻ _ : State, g 0 ∂epochStateLaw ⟨1, D⟩ 0 :=
      lintegral_congr_ae (hidx.mono (fun _ h => by rw [h]))
    _ = g 0 := by
      rw [lintegral_const, first_epoch_mass_one _ (by change (0 : ℕ) < 1; decide), mul_one]

theorem all_offset_epoch_level_expectation (D : ℤ) (v : ℕ) (g : ℕ → ℝ≥0∞) :
    (∫⁻ q, g (epochIndex q) ∂epochStateLaw ⟨1, D⟩ v) = levelExpectENN v g 0 := by
  induction v generalizing g with
  | zero => exact first_epoch_level_expectation D g
  | succ v ih => rw [actual_consecutive_level_row, ih, levelExpectENN_row]

theorem all_offset_epoch_mass (D : ℤ) (v : ℕ) :
    epochLaw ⟨1, D⟩ v univ = ENNReal.ofReal (levelSurvival v) := by
  have h := all_offset_epoch_level_expectation D v (fun _ => 1)
  rw [lintegral_const, one_mul] at h
  have hm : epochLaw ⟨1, D⟩ v univ = epochStateLaw ⟨1, D⟩ v univ := by
    rw [epochLaw_mass, epochStateLaw_mass]
  rw [hm, h]
  simpa only [levelSurvival, ENNReal.ofReal_one] using
    (ofReal_levelExpect (f := fun _ => (1 : ℝ)) (fun _ => by norm_num) v 0).symm

theorem all_offset_epochNormalizer_eq (D : ℤ) (m : ℕ) :
    epochNormalizer ⟨1, D⟩ m = levelNormalizer m := by
  unfold epochNormalizer epochOccupation levelNormalizer
  rw [sum_apply]
  simp_rw [all_offset_epoch_mass D]
  rw [← ENNReal.ofReal_sum_of_nonneg]
  · apply ENNReal.toReal_ofReal
    exact Finset.sum_nonneg (fun n _ => levelExpect_nonneg (fun _ => by norm_num) n 0)
  · intro n _
    exact levelExpect_nonneg (fun _ => by norm_num) n 0

theorem all_offset_epochNormalizer_tendsto_atTop (D : ℤ) :
    Tendsto (epochNormalizer ⟨1, D⟩) atTop atTop := by
  apply levelNormalizer_tendsto_atTop.congr'
  exact Eventually.of_forall (fun m => (all_offset_epochNormalizer_eq D m).symm)

end
end Collatz.N04EpochStartup
