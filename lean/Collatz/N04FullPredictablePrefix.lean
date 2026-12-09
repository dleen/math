import Collatz.N04PredictableBiasTypicality
import Collatz.N04LaggedBiasControl
import Collatz.N04FullBiasEnvelope
import Collatz.N04NormalizerUpper
import Collatz.N04ActualClockPayments

/-!
# Nonnegative full predictable prefix payments

This module keeps the complete killed epoch Cesaro score nonnegative by taking
its absolute value on the high domain `level > 4L+1` and zero below the
boundary.  Prefixes are sums over the actual epoch cuts, so their integrals
are exactly sums against the defective `epochStateLaw`; no survival
conditioning or pathwise ratio is introduced.
-/

namespace Collatz.N04FullPredictablePrefix

noncomputable section

open Set MeasureTheory Filter
open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04ClockMartingale
open Collatz.N04ClockTypicality Collatz.N04EpochOccupation
open Collatz.N04EpochRestartLaw Collatz.N04EpochLevelLaw Collatz.N04ExcursionProcess
open Collatz.N04EpochExtraction
open Collatz.N04EpochResolvent Collatz.N04FullTypicalityTransport
open Collatz.N04PredictableBiasTypicality
open Collatz.N04FullBiasEnvelope Collatz.N04NormalizerUpper
open Collatz.N04ActualReturnInvariance Collatz.N04EpochStartup
open scoped ENNReal BigOperators Topology Classical

local instance prefixMeasurableState : MeasurableSpace State := ⊤
local instance prefixMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance prefixBorelZ2 : BorelSpace Z2 := ⟨rfl⟩
local instance prefixFiniteState (p : State) (v : ℕ) : IsFiniteMeasure (epochStateLaw p v) :=
  ⟨by rw [epochStateLaw_mass]; exact measure_lt_top clockTapeLaw _⟩

def fullScore (k L : ℕ) (p : State) : ℝ≥0∞ :=
  if 4 * L + 1 < p.level then
    ENNReal.ofReal |epochCesaro (cappedEpochBias k) L p| else 0

def fullScoreReal (k L : ℕ) (p : State) : ℝ :=
  if 4 * L + 1 < p.level then |epochCesaro (cappedEpochBias k) L p| else 0

def envelopeState (k L : ℕ) (p : State) : ℝ :=
  if 4 * L + 1 < p.level then levelHaarEnvelope k L (epochIndex p : Z2) else 0

theorem fullScoreReal_measurable (k L : ℕ) : Measurable (fullScoreReal k L) := measurable_from_top

theorem envelopeState_measurable (k L : ℕ) : Measurable (envelopeState k L) := measurable_from_top

theorem fullScoreReal_bound (k L : ℕ) (p : State) :
    |fullScoreReal k L p| ≤ (k : ℝ) + 1 := by
  unfold fullScoreReal
  split_ifs
  · simp only [abs_abs]
    exact Collatz.N04ActualClockPayments.epochCesaro_capped_abs_le k L p
  · have hB : (0 : ℝ) ≤ (k : ℝ) + 1 := by positivity
    simpa only [abs_zero] using hB

theorem fullScoreReal_nonneg (k L : ℕ) (p : State) : 0 ≤ fullScoreReal k L p := by
  unfold fullScoreReal
  split_ifs
  · exact abs_nonneg _
  · exact le_rfl

theorem envelopeState_nonneg (k L : ℕ) (p : State) : 0 ≤ envelopeState k L p := by
  unfold envelopeState
  split_ifs
  · exact levelHaarEnvelope_nonneg _ _ _
  · simp

theorem envelopeState_le (k L : ℕ) (A : ℝ) (hL : 0 < L)
    (hA : haarBiasBound k L ≤ A) (p : State) : envelopeState k L p ≤ A := by
  unfold envelopeState
  split_ifs with hp
  · exact (levelHaarEnvelope_le k L (epochIndex p : Z2) hL).trans hA
  · exact (haarBiasBound_nonneg k L).trans hA

theorem fullScoreReal_epoch_decomposition (k L : ℕ) (p : State)
    (_hp : integerEpoch p) :
    fullScoreReal k L p = predictableTypicalityTest k L p + envelopeState k L p := by
  unfold fullScoreReal predictableTypicalityTest envelopeState
  split_ifs <;> ring

theorem statePayment_mass_normalizer (p : State) (m : ℕ) :
    (∑ v ∈ Finset.range m, (epochStateLaw p v).real univ) = epochNormalizer p m := by
  have hfinite (v : ℕ) : epochLaw p v univ ≠ ∞ :=
    ne_of_lt ((epochLaw_mass_le_one p v).trans_lt (by simp))
  rw [epochNormalizer, epochOccupation, sum_apply,
    ENNReal.toReal_sum (fun v _ => hfinite v)]
  apply Finset.sum_congr rfl
  intro v _
  rw [measureReal_def, epochStateLaw_mass, epochLaw_mass]

theorem statePayment_const (p : State) (m : ℕ) (A : ℝ) :
    statePayment p m (fun _ => A) = A * epochNormalizer p m := by
  unfold statePayment
  simp only [integral_const, smul_eq_mul]
  rw [← Finset.sum_mul, statePayment_mass_normalizer]
  ring

theorem statePayment_envelope_le (D : ℤ) (k L : ℕ) (A : ℝ) (hL : 0 < L)
    (hA : haarBiasBound k L ≤ A) (m : ℕ) :
    statePayment ⟨1, D⟩ m (envelopeState k L) ≤
      A * epochNormalizer ⟨1, D⟩ m := by
  calc
    _ ≤ statePayment ⟨1, D⟩ m (fun _ => A) := by
      unfold statePayment
      apply Finset.sum_le_sum
      intro v _
      have hi : Integrable (envelopeState k L) (epochStateLaw ⟨1, D⟩ v) := by
        apply Integrable.of_bound (envelopeState_measurable k L).aestronglyMeasurable A
        exact Eventually.of_forall (fun q => by
          rw [Real.norm_eq_abs, abs_of_nonneg (envelopeState_nonneg k L q)]
          exact envelopeState_le k L A hL hA q)
      exact integral_mono hi (integrable_const A) (fun q => envelopeState_le k L A hL hA q)
    _ = _ := statePayment_const ⟨1, D⟩ m A

theorem fullScore_statePayment_le (D : ℤ) (k L : ℕ) (A ε : ℝ) (hL : 0 < L)
    (hA : haarBiasBound k L ≤ A) (hε : 0 < ε) :
    ∀ᶠ m in atTop,
      statePayment ⟨1, D⟩ m (fullScoreReal k L) /
          epochNormalizer ⟨1, D⟩ m ≤ A + ε := by
  have hc := actual_predictable_statePayment_typicality D k L
  have he : ∀ᶠ m in atTop,
      |statePayment ⟨1, D⟩ m (predictableTypicalityTest k L) /
          epochNormalizer ⟨1, D⟩ m| < ε :=
    by
      have ht := hc.abs
      simp only [abs_zero] at ht
      exact ht.eventually_lt_const hε
  filter_upwards [he, (all_offset_epochNormalizer_tendsto_atTop D).eventually_gt_atTop 0]
    with m hm hnorm
  have hdecomp : statePayment ⟨1, D⟩ m (fullScoreReal k L) =
      statePayment ⟨1, D⟩ m (predictableTypicalityTest k L) +
        statePayment ⟨1, D⟩ m (envelopeState k L) := by
    unfold statePayment
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v _
    have hi : Integrable (fullScoreReal k L) (epochStateLaw ⟨1, D⟩ v) :=
      Integrable.of_bound (fullScoreReal_measurable k L).aestronglyMeasurable
        ((k : ℝ) + 1) (Eventually.of_forall (fun p => by
          simpa only [Real.norm_eq_abs] using fullScoreReal_bound k L p))
    have hj : Integrable (envelopeState k L) (epochStateLaw ⟨1, D⟩ v) := by
      apply Integrable.of_bound (envelopeState_measurable k L).aestronglyMeasurable A
      exact Eventually.of_forall (fun p => by
        rw [Real.norm_eq_abs, abs_of_nonneg (envelopeState_nonneg k L p)]
        exact envelopeState_le k L A hL hA p)
    have heq : fullScoreReal k L =ᵐ[epochStateLaw ⟨1, D⟩ v]
        (fun p => predictableTypicalityTest k L p + envelopeState k L p) := by
      filter_upwards [epochStateLaw_ae_epoch ⟨1, D⟩ v] with p hp
      exact fullScoreReal_epoch_decomposition k L p hp
    have htest : Integrable (predictableTypicalityTest k L) (epochStateLaw ⟨1, D⟩ v) := by
      apply (hi.sub hj).congr
      filter_upwards [heq] with p hp
      change fullScoreReal k L p - envelopeState k L p = predictableTypicalityTest k L p
      linarith
    rw [integral_congr_ae heq]
    exact integral_add htest hj
  rw [hdecomp, add_div]
  have henv := statePayment_envelope_le D k L A hL hA m
  have henv' : statePayment ⟨1, D⟩ m (envelopeState k L) /
      epochNormalizer ⟨1, D⟩ m ≤ A := by
    rw [div_le_iff₀ hnorm]
    simpa [mul_comm] using henv
  have hcent : statePayment ⟨1, D⟩ m (predictableTypicalityTest k L) /
      epochNormalizer ⟨1, D⟩ m < ε := (abs_lt.mp hm).2
  have hsum := add_le_add hcent.le henv'
  simpa only [add_comm] using hsum

theorem fullScore_statePayment_sqrt_bound (D : ℤ) (k L : ℕ) (A ε : ℝ) (hL : 0 < L)
    (hA : haarBiasBound k L ≤ A) (hε : 0 < ε) :
    ∀ᶠ m in atTop,
      statePayment ⟨1, D⟩ m (fullScoreReal k L) ≤
        84 * (A + ε) * Real.sqrt (m : ℝ) := by
  filter_upwards [fullScore_statePayment_le D k L A ε hL hA hε,
    (all_offset_epochNormalizer_tendsto_atTop D).eventually_gt_atTop 0] with m hm hmpos
  have hnorm := actual_epochNormalizer_sqrt_upper D m
  have hpos : 0 ≤ epochNormalizer ⟨1, D⟩ m := by positivity
  have hAeps : 0 ≤ A + ε := by
    have := haarBiasBound_nonneg k L
    linarith
  have hpay := (div_le_iff₀ hmpos).mp hm
  calc
    _ ≤ (A + ε) * epochNormalizer ⟨1, (D : ℤ)⟩ m := hpay
    _ ≤ (A + ε) * (84 * Real.sqrt (m : ℝ)) :=
      mul_le_mul_of_nonneg_left hnorm hAeps
    _ = 84 * (A + ε) * Real.sqrt (m : ℝ) := by ring

def fullEpochScore (k L : ℕ) (p : State) (v : ℕ) (Z : Tape) : ℝ≥0∞ :=
  ∑' r : ℕ, (epochCut p v r).indicator
    (fun W => fullScore k L (excursionState r p W)) Z

def fullPredictablePrefix (k L : ℕ) (p : State) (m : ℕ) (Z : Tape) : ℝ≥0∞ :=
  ∑ v ∈ Finset.range m, fullEpochScore k L p v Z

theorem measurable_fullScore (k L : ℕ) : Measurable (fullScore k L) :=
  measurable_from_top

theorem fullScore_nonneg (k L : ℕ) (p : State) : 0 ≤ fullScore k L p := by
  exact bot_le

theorem fullScore_le (k L : ℕ) (p : State) :
    fullScore k L p ≤ ENNReal.ofReal ((k : ℝ) + 1) := by
  unfold fullScore
  split_ifs with hp
  · apply ENNReal.ofReal_le_ofReal
    exact Collatz.N04ActualClockPayments.epochCesaro_capped_abs_le k L p
  · simp

theorem measurable_fullEpochScore (k L : ℕ) (p : State) (v : ℕ) :
    Measurable (fullEpochScore k L p v) := by
  apply Measurable.tsum
  intro r
  exact ((measurable_fullScore k L).comp (measurable_excursionState r p)).indicator
    (measurableSet_epochCut p v r)

theorem measurable_fullPredictablePrefix (k L : ℕ) (p : State) (m : ℕ) :
    Measurable (fullPredictablePrefix k L p m) :=
  Finset.measurable_sum _ (fun v _ => measurable_fullEpochScore k L p v)

theorem fullPredictablePrefix_mono (k L : ℕ) (p : State) (Z : Tape) :
    Monotone (fun m => fullPredictablePrefix k L p m Z) := by
  apply monotone_nat_of_le_succ
  intro m
  unfold fullPredictablePrefix
  rw [Finset.sum_range_succ]
  exact le_self_add

theorem integral_fullPredictablePrefix (k L : ℕ) (p : State) (m : ℕ) :
    (∫⁻ Z, fullPredictablePrefix k L p m Z ∂clockTapeLaw) =
      ∑ v ∈ Finset.range m, ∫⁻ q, fullScore k L q ∂epochStateLaw p v := by
  unfold fullPredictablePrefix
  rw [lintegral_finsetSum _
    (fun v _ => measurable_fullEpochScore k L p v)]
  apply Finset.sum_congr rfl
  intro v _
  unfold fullEpochScore
  change (∫⁻ Z, ∑' r : ℕ, (epochCut p v r).indicator
    (fullScore k L ∘ excursionState r p) Z ∂clockTapeLaw) = _
  rw [lintegral_tsum (fun r =>
    (((measurable_fullScore k L).comp (measurable_excursionState r p)).indicator
      (measurableSet_epochCut p v r)).aemeasurable),
    epochStateLaw_eq_sum, lintegral_sum_measure]
  apply tsum_congr
  intro r
  rw [lintegral_indicator (measurableSet_epochCut p v r),
    lintegral_map (measurable_from_top (f := fullScore k L))
      (measurable_excursionState r p)]
  rfl

theorem integral_fullPredictablePrefix_le (k L : ℕ) (p : State) (m : ℕ) :
    (∫⁻ Z, fullPredictablePrefix k L p m Z ∂clockTapeLaw) ≤
      ENNReal.ofReal ((k : ℝ) + 1) * ENNReal.ofReal (epochNormalizer p m) := by
  rw [integral_fullPredictablePrefix]
  calc
    _ ≤ ∑ v ∈ Finset.range m,
        ENNReal.ofReal ((k : ℝ) + 1) * epochStateLaw p v univ := by
      apply Finset.sum_le_sum
      intro v _
      exact (lintegral_mono (fun q => fullScore_le k L q)).trans_eq (lintegral_const _)
    _ = ENNReal.ofReal ((k : ℝ) + 1) * (epochOccupation p m univ) := by
      rw [← Finset.mul_sum, epochOccupation, sum_apply]
      congr 1
      apply Finset.sum_congr rfl
      intro v _
      rw [epochStateLaw_mass, epochLaw_mass]
    _ = _ := by
      rw [epochNormalizer, ENNReal.ofReal_toReal (epochOccupation_mass_ne_top p m)]

theorem fullScore_eq_ofReal (k L : ℕ) (p : State) :
    fullScore k L p = ENNReal.ofReal (fullScoreReal k L p) := by
  unfold fullScore fullScoreReal
  split_ifs <;> simp only [ENNReal.ofReal_zero]

/-- Exact nonnegative expectation, retaining the signed source state and
every defective chronological epoch mass. -/
theorem integral_fullPredictablePrefix_real (k L : ℕ) (p : State) (m : ℕ) :
    (∫⁻ Z, fullPredictablePrefix k L p m Z ∂clockTapeLaw) =
      ENNReal.ofReal (statePayment p m (fullScoreReal k L)) := by
  rw [integral_fullPredictablePrefix]
  have heq (v : ℕ) : (∫⁻ q, fullScore k L q ∂epochStateLaw p v) =
      ENNReal.ofReal (∫ q, fullScoreReal k L q ∂epochStateLaw p v) := by
    simp_rw [fullScore_eq_ofReal]
    have hi : Integrable (fullScoreReal k L) (epochStateLaw p v) :=
      Integrable.of_bound (fullScoreReal_measurable k L).aestronglyMeasurable
        ((k : ℝ) + 1) (Eventually.of_forall (fun q => by
          simpa only [Real.norm_eq_abs] using fullScoreReal_bound k L q))
    exact (ofReal_integral_eq_lintegral_ofReal hi
      (Eventually.of_forall (fullScoreReal_nonneg k L))).symm
  simp_rw [heq]
  rw [← ENNReal.ofReal_sum_of_nonneg (fun v _ => integral_nonneg (fullScoreReal_nonneg k L))]
  rfl

/-- Every desired critical coefficient is obtained by choosing one fixed
lag, then the count horizon. The lag is independent of the signed offset;
the finite onset may depend on that offset, as the N04 consumer requires. -/
theorem exists_fullPrefix_small_sqrt_budget (k : ℕ) (C : ℝ) (hC : 0 < C) :
    ∃ L : ℕ, 0 < L ∧ ∀ D : ℤ, ∀ᶠ m : ℕ in atTop,
      (∫⁻ Z, fullPredictablePrefix k L ⟨1, D⟩ m Z ∂clockTapeLaw) ≤
        ENNReal.ofReal (C * Real.sqrt (m : ℝ)) := by
  have hsmall : 0 < C / 168 := by positivity
  obtain ⟨L, hL, hA⟩ := ((eventually_ge_atTop (1 : ℕ)).and
    ((haarBiasBound_tendsto_zero k).eventually_lt_const hsmall)).exists
  have hLp : 0 < L := by omega
  refine ⟨L, hLp, ?_⟩
  intro D
  filter_upwards [fullScore_statePayment_sqrt_bound D k L (haarBiasBound k L)
    (C / 168) hLp le_rfl hsmall] with m hm
  rw [integral_fullPredictablePrefix_real]
  apply ENNReal.ofReal_le_ofReal
  have hc : 84 * (haarBiasBound k L + C / 168) ≤ C := by linarith
  exact hm.trans (mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg _))

end
end Collatz.N04FullPredictablePrefix
