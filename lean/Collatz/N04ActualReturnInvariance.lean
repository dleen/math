import Collatz.N04FiniteReturnComparison
import Collatz.N04OccupationLimitStationarity
import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed

/-!
# One-sided finite-return passage for actual occupation

Nonnegative first-return truncations lie below the actual restart law outside
a finite physical strip. The actual Green bound pays the strip, and the
complete killed-state telescoping pays the transition defect. Thus every
actual weak limit satisfies finite literal-return subinvariance. Countable
nonnegative return sums and the already proved mean-nine mass conservation
are the final consumers; no return invariance is assumed.
-/

namespace Collatz.N04ActualReturnInvariance

noncomputable section

open Set MeasureTheory Filter ProbabilityTheory Function
open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04ClockMartingale
open Collatz.N04ClockControl Collatz.N04EpochTransition Collatz.N04EpochOccupation
open Collatz.N04ExcursionProcess Collatz.N04EpochExtraction Collatz.N04EpochRestartLaw
open Collatz.N04EpochLevelLaw Collatz.N04ActualEpochDefect Collatz.N04EpochStartup
open Collatz.N04FullStateReturnExtraction Collatz.N04FiniteReturnComparison
open Collatz.N04FiniteReturnContinuity Collatz.N04KilledEpochOccupation
open Collatz.N04LevelGridLimit Collatz.N04OccupationLimitStationarity
open scoped ENNReal BigOperators Topology Classical

local instance invarianceMeasurableState : MeasurableSpace State := ⊤
local instance invarianceMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance invarianceBorelZ2 : BorelSpace Z2 := ⟨rfl⟩
local instance invarianceFiniteState (p : State) (v : ℕ) : IsFiniteMeasure (epochStateLaw p v) :=
  ⟨by rw [epochStateLaw_mass]; exact measure_lt_top clockTapeLaw _⟩
local instance invarianceFiniteChart (p : State) (v : ℕ) : IsFiniteMeasure (epochLaw p v) :=
  ⟨by rw [epochLaw_mass]; exact measure_lt_top clockTapeLaw _⟩
local instance invarianceFiniteOccupation (p : State) (m : ℕ) : IsFiniteMeasure (epochOccupation p m) :=
  ⟨(epochOccupation_mass_le p m).trans_lt (by finiteness)⟩
local instance invarianceFiniteNormalized (D : ℤ) (m : ℕ) :
    IsFiniteMeasure (normalizedEpochOccupation ⟨1, D⟩ m) := normalizedOccupation_finite D m

theorem rawEmbed_eq_epochEmbed (p : State) (hp : integerEpoch p) :
    rawEmbed p = epochEmbed (epochCoordinate p) := by
  obtain ⟨hs, _hD⟩ := (integerEpoch_iff p).mp hp
  have hlevel : p.level = 2 * ((p.level - 1) / 2) + 1 := by omega
  apply Prod.ext
  · change (p.level : Z2) = 2 * (((p.level - 1) / 2 : ℕ) : Z2) + 1
    exact_mod_cast hlevel
  · rfl

def statePayment (p : State) (m : ℕ) (f : State → ℝ) : ℝ :=
  ∑ v ∈ Finset.range m, ∫ q, f q ∂epochStateLaw p v

theorem epoch_chart_integral (p : State) (v : ℕ) (f : RawState → ℝ) (hf : Continuous f) :
    (∫ z, f (epochEmbed z) ∂epochLaw p v) =
      ∫ q, f (rawEmbed q) ∂epochStateLaw p v := by
  rw [← map_epochCoordinate_epochStateLaw]
  change (∫ z, (f ∘ epochEmbed) z ∂Measure.map epochCoordinate (epochStateLaw p v)) = _
  rw [
    integral_map_of_stronglyMeasurable (measurable_from_top (f := epochCoordinate))
      (hf.comp continuous_epochEmbed).stronglyMeasurable]
  apply integral_congr_ae
  filter_upwards [epochStateLaw_ae_epoch p v] with q hq
  rw [rawEmbed_eq_epochEmbed q hq]
  rfl

theorem occupation_chart_integral (p : State) (m : ℕ) (f : RawState → ℝ) (hf : Continuous f) :
    (∫ z, f (epochEmbed z) ∂epochOccupation p m) = statePayment p m (f ∘ rawEmbed) := by
  rw [epochOccupation, integral_finsetSum_measure]
  · unfold statePayment
    apply Finset.sum_congr rfl
    intro v _
    exact epoch_chart_integral p v f hf
  · intro v _
    exact (hf.comp continuous_epochEmbed).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)

theorem normalized_chart_integral (D : ℤ) (m : ℕ) (f : RawState → ℝ) (hf : Continuous f) :
    (∫ z, f (epochEmbed z) ∂normalizedEpochOccupation ⟨1, D⟩ m) =
      statePayment ⟨1, D⟩ m (f ∘ rawEmbed) / epochNormalizer ⟨1, D⟩ m := by
  rw [normalizedEpochOccupation, integral_smul_measure, ENNReal.toReal_inv,
    occupation_chart_integral _ m f hf, smul_eq_mul]
  change (epochNormalizer ⟨1, D⟩ m)⁻¹ * _ = _
  ring

theorem finiteFullNextEpoch_le_restart {f : State → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hf : ∀ q, |f q| ≤ B) (hf0 : ∀ q, 0 ≤ f q) (H : ℕ) (p : State)
    (hp : integerEpoch p) : finiteFullNextEpoch f H p ≤ restartIntegral f p := by
  have hm : Monotone (fun n => finiteFullNextEpoch f n p) := by
    apply monotone_nat_of_le_succ
    intro n
    rw [finiteFullNextEpoch_eq_cut_sum hB hf n p hp,
      finiteFullNextEpoch_eq_cut_sum hB hf (n + 1) p hp]
    conv_rhs => rw [Finset.sum_range_succ]
    exact le_add_of_nonneg_right (show 0 ≤ ∫ Z in epochCut p 1 (n + 1 + 1),
      f (excursionState (n + 1 + 1) p Z) ∂clockTapeLaw from integral_nonneg (fun Z => hf0 _))
  exact ge_of_tendsto (finiteFullNextEpoch_tendsto_restartIntegral hB hf p hp)
    (eventually_atTop.2 ⟨H, fun n hn => hm hn⟩)

def lowState (C : ℕ) : Set State := {q | epochIndex q ≤ C}

theorem lowState_is_levelCells (C : ℕ) :
    lowState C = epochCoordinate ⁻¹' Collatz.N04EpochExtraction.lowLevelCells C := by
  ext q
  simp only [lowState, Collatz.N04EpochExtraction.lowLevelCells, Set.mem_ofPred_eq,
    Set.mem_preimage, Set.mem_iUnion, Collatz.N04EpochExtraction.levelCell]
  constructor
  · intro hq
    refine ⟨epochIndex q, Finset.mem_range.mpr (by omega), ?_⟩
    rfl
  · rintro ⟨j, hj, hlevel⟩
    change ((epochIndex q : ℕ) : Z2) = (j : Z2) at hlevel
    have hi : epochIndex q = j := Nat.cast_injective hlevel
    rw [hi]
    exact Nat.le_of_lt_succ (Finset.mem_range.mp hj)

theorem lowState_payment_le (D : ℤ) (m C : ℕ) :
    statePayment ⟨1, D⟩ m ((lowState C).indicator (fun _ => (1 : ℝ))) ≤ 2 * (C + 1 : ℕ) := by
  have hmass (v : ℕ) : epochStateLaw ⟨1, D⟩ v (lowState C) =
      epochLaw ⟨1, D⟩ v (Collatz.N04EpochExtraction.lowLevelCells C) := by
    rw [← map_epochCoordinate_epochStateLaw, lowState_is_levelCells]
    rw [Measure.map_apply (measurable_from_top (f := epochCoordinate))]
    exact MeasurableSet.iUnion (fun j => MeasurableSet.iUnion
      (fun _ => Collatz.N04EpochExtraction.measurableSet_levelCell j))
  have hreal : statePayment ⟨1, D⟩ m ((lowState C).indicator (fun _ => (1 : ℝ))) =
      (epochOccupation ⟨1, D⟩ m).real (Collatz.N04EpochExtraction.lowLevelCells C) := by
    unfold statePayment
    have hone (v : ℕ) : (∫ q, (lowState C).indicator (fun _ => (1 : ℝ)) q
        ∂epochStateLaw ⟨1, D⟩ v) = (epochStateLaw ⟨1, D⟩ v).real (lowState C) := by
      change (∫ q, (lowState C).indicator (1 : State → ℝ) q ∂epochStateLaw ⟨1, D⟩ v) = _
      exact integral_indicator_one (show MeasurableSet (lowState C) from trivial)
    simp_rw [hone,
      measureReal_def, hmass]
    rw [epochOccupation, sum_apply,
      ENNReal.toReal_sum (fun v _ => measure_ne_top (epochLaw ⟨1, D⟩ v) _)]
  rw [hreal]
  have h := ENNReal.toReal_mono (by finiteness)
    (epochOccupation_lowLevelCells_le m C D)
  simpa only [measureReal_def, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
    ENNReal.toReal_natCast] using h

theorem finiteReturnReward_le_restart_plus_strip (f : RawState → ℝ) (B : ℝ)
    (hB : 0 ≤ B) (hf : ∀ z, |f z| ≤ B) (hf0 : ∀ z, 0 ≤ f z)
    (H : ℕ) (p : State) (hp : integerEpoch p) :
    finiteReturnReward f (H + 1) (rawEmbed p) ≤ restartIntegral (f ∘ rawEmbed) p +
      B * (lowState (H + 1)).indicator (fun _ => 1) p := by
  have hb (q : State) : |(f ∘ rawEmbed) q| ≤ B := hf _
  have hnonneg (q : State) : 0 ≤ (f ∘ rawEmbed) q := hf0 _
  by_cases hlevel : H + 1 < p.level
  · have hle := finiteFullNextEpoch_le_restart hB hb hnonneg H p hp
    rw [finiteFullNextEpoch_compact_agreement f H p hlevel] at hle
    exact hle.trans (le_add_of_nonneg_right (mul_nonneg hB
      (by by_cases h : p ∈ lowState (H + 1) <;> simp [h])))
  · have hlow : p ∈ lowState (H + 1) := by
      change (p.level - 1) / 2 ≤ H + 1
      omega
    rw [Set.indicator_of_mem hlow, mul_one]
    have ht := finiteReturnReward_abs_le hB hf (H + 1) (rawEmbed p)
    have hr : 0 ≤ restartIntegral (f ∘ rawEmbed) p := integral_nonneg hnonneg
    linarith [le_abs_self (finiteReturnReward f (H + 1) (rawEmbed p))]

theorem fixed_cap_occupation_le (D : ℤ) (m H : ℕ) (f : RawState → ℝ) (_hc : Continuous f)
    (B : ℝ) (hB : 0 ≤ B) (hf : ∀ z, |f z| ≤ B) (hf0 : ∀ z, 0 ≤ f z) :
    statePayment ⟨1, D⟩ m ((finiteReturnReward f (H + 1)) ∘ rawEmbed) ≤
      statePayment ⟨1, D⟩ m (f ∘ rawEmbed) + occupationDefect ⟨1, D⟩ m (f ∘ rawEmbed) +
        B * (2 * (H + 2 : ℕ)) := by
  have hb (q : State) : |(f ∘ rawEmbed) q| ≤ B := hf _
  have hle : statePayment ⟨1, D⟩ m ((finiteReturnReward f (H + 1)) ∘ rawEmbed) ≤
      (∑ v ∈ Finset.range m, ∫ q, restartIntegral (f ∘ rawEmbed) q ∂epochStateLaw ⟨1, D⟩ v) +
        B * statePayment ⟨1, D⟩ m ((lowState (H + 1)).indicator (fun _ => 1)) := by
    unfold statePayment
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro v _
    have hi0 := integrable_epoch_test ⟨1, D⟩ v
      ((finiteReturnReward f (H + 1)) ∘ rawEmbed) B
        (fun q => finiteReturnReward_abs_le hB hf (H + 1) (rawEmbed q))
    have hi1 := integrable_epoch_test ⟨1, D⟩ v (restartIntegral (f ∘ rawEmbed)) B
      (fun q => epochIntegral_abs_le q 1 _ B hB hb)
    have hi2 : Integrable ((lowState (H + 1)).indicator (fun _ : State => (1 : ℝ)))
        (epochStateLaw ⟨1, D⟩ v) := (integrable_const 1).indicator trivial
    rw [← integral_const_mul, ← integral_add hi1 (hi2.const_mul B)]
    apply integral_mono_ae hi0 (hi1.add (hi2.const_mul B))
    filter_upwards [epochStateLaw_ae_epoch ⟨1, D⟩ v] with q hq
    exact finiteReturnReward_le_restart_plus_strip f B hB hf hf0 H q hq
  have hsum : (∑ v ∈ Finset.range m, ∫ q, restartIntegral (f ∘ rawEmbed) q
      ∂epochStateLaw ⟨1, D⟩ v) = statePayment ⟨1, D⟩ m (f ∘ rawEmbed) +
        occupationDefect ⟨1, D⟩ m (f ∘ rawEmbed) := by
    unfold statePayment occupationDefect epochIntegral
    rw [Finset.sum_sub_distrib]
    ring
  rw [hsum] at hle
  have hstrip := mul_le_mul_of_nonneg_left (lowState_payment_le D m (H + 1)) hB
  have heq : (H + 1 + 1 : ℕ) = H + 2 := by omega
  rw [heq] at hstrip
  exact hle.trans (add_le_add le_rfl hstrip)

/-- Every actual weak limit satisfies the one-sided finite raw-return
inequality. No literal stationarity, good-corridor, or Haar supplier premise. -/
theorem actual_weak_limit_finite_return_le (D : ℤ) (s : ℕ → ℕ) (ν : Measure RawState)
    [IsFiniteMeasure ν] (hw : WeakOccupationLimit D s ν) (H : ℕ)
    (f : RawState → ℝ) (hc : Continuous f) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ z, |f z| ≤ B) (hf0 : ∀ z, 0 ≤ f z) :
    (∫ z, finiteReturnReward f (H + 1) (epochEmbed z) ∂ν) ≤
      ∫ z, f (epochEmbed z) ∂ν := by
  have hl := hw.2 (fun z => finiteReturnReward f (H + 1) (epochEmbed z))
    ((continuous_finiteReturnReward hc (H + 1)).comp continuous_epochEmbed)
  have ht := hw.2 (fun z => f (epochEmbed z)) (hc.comp continuous_epochEmbed)
  have hdef := (all_offset_normalized_killed_defect_limit D (f ∘ rawEmbed) B hB
    (fun q => hf _)).comp hw.1
  have hn := (all_offset_epochNormalizer_tendsto_atTop D).comp hw.1
  have hstrip : Tendsto (fun i => (B * (2 * (H + 2 : ℕ))) /
      epochNormalizer ⟨1, D⟩ (s i)) atTop (𝓝 0) := tendsto_const_nhds.div_atTop hn
  have hr := (ht.add hdef).add hstrip
  simp only [add_zero] at hr
  apply le_of_tendsto_of_tendsto hl hr
  filter_upwards [hn.eventually_gt_atTop 0] with i hi
  rw [normalized_chart_integral D (s i) (finiteReturnReward f (H + 1))
      (continuous_finiteReturnReward hc _), normalized_chart_integral D (s i) f hc]
  have h := div_le_div_of_nonneg_right (fixed_cap_occupation_le D (s i) H f hc B hB hf hf0) hi.le
  simpa only [add_div, Function.comp_apply] using h

theorem lintegral_truncated_embedded (ν : Measure RawState) (H : ℕ)
    (f : RawState → ℝ) (hc : Continuous f) (hf0 : ∀ z, 0 ≤ f z) :
    (∫⁻ z, ENNReal.ofReal (f z) ∂truncatedReturnLaw (epochRawLaw ν) H) =
      ∫⁻ z, ENNReal.ofReal (finiteReturnReward f H (epochEmbed z)) ∂ν := by
  rw [truncatedReturnLaw_eq_comp,
    Measure.lintegral_bind (finiteReturnKernel H).aemeasurable
      hc.measurable.ennreal_ofReal.aemeasurable]
  have hp (z : RawState) : (∫⁻ y, ENNReal.ofReal (f y) ∂finiteReturnKernel H z) =
      ENNReal.ofReal (finiteReturnReward f H z) := by
    change (∫⁻ y, (ENNReal.ofReal ∘ f) y ∂finiteReturnKernel H z) = _
    rw [lintegral_finiteReturnKernel (ENNReal.continuous_ofReal.comp hc)]
    exact (ofReal_finiteReturnReward hf0 H z).symm
  simp_rw [hp]
  rw [epochRawLaw, lintegral_map
    (continuous_finiteReturnReward hc H).measurable.ennreal_ofReal
      continuous_epochEmbed.measurable]

/-- Nonnegative literal return subinvariance is obtained by monotone finite
return sums. This avoids an unproved uniform full-return continuity claim. -/
theorem actual_weak_limit_return_lintegral_le (D : ℤ) (s : ℕ → ℕ) (ν : Measure RawState)
    [IsFiniteMeasure ν] (hw : WeakOccupationLimit D s ν)
    (f : RawState → ℝ) (hc : Continuous f) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ z, |f z| ≤ B) (hf0 : ∀ z, 0 ≤ f z) :
    (∫⁻ z, ENNReal.ofReal (f z) ∂returnLaw (epochRawLaw ν)) ≤
      ∫⁻ z, ENNReal.ofReal (f z) ∂epochRawLaw ν := by
  rw [returnLaw, lintegral_sum_measure]
  apply ENNReal.tsum_le_of_sum_range_le
  intro H
  by_cases hzero : H = 0
  · subst H
    simp only [Finset.range_zero, Finset.sum_empty, zero_le]
  · obtain ⟨K, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hzero
    have hbound := actual_weak_limit_finite_return_le D s ν hw K f hc B hB hf hf0
    have hil : Integrable (fun z => finiteReturnReward f (K + 1) (epochEmbed z)) ν :=
      ((continuous_finiteReturnReward hc (K + 1)).comp continuous_epochEmbed).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hleft := ofReal_integral_eq_lintegral_ofReal
      hil
      (Eventually.of_forall (fun z => finiteReturnReward_nonneg hf0 _ _))
    have hir : Integrable (fun z => f (epochEmbed z)) ν :=
      (hc.comp continuous_epochEmbed).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hright := ofReal_integral_eq_lintegral_ofReal hir
      (Eventually.of_forall (fun z => hf0 _))
    have h := ENNReal.ofReal_le_ofReal hbound
    rw [hleft, hright] at h
    rw [← lintegral_finsetSum_measure, ← truncatedReturnLaw,
      lintegral_truncated_embedded ν (K + 1) f hc hf0]
    rw [epochRawLaw, lintegral_map hc.measurable.ennreal_ofReal continuous_epochEmbed.measurable]
    exact h

theorem actual_weak_limit_return_integral_le (D : ℤ) (s : ℕ → ℕ) (ν : Measure RawState)
    [IsFiniteMeasure ν] (hw : WeakOccupationLimit D s ν)
    (f : RawState → ℝ) (hc : Continuous f) (B : ℝ) (hB : 0 ≤ B)
    (hf : ∀ z, |f z| ≤ B) (hf0 : ∀ z, 0 ≤ f z) :
    (∫ z, f z ∂returnLaw (epochRawLaw ν)) ≤ ∫ z, f z ∂epochRawLaw ν := by
  let := actual_weak_limit_probability D s ν hw
  let := epochRawLaw_probability ν
  let := (actual_weak_limit_return_budget D s ν hw).2
  have hi (μ : Measure RawState) [IsFiniteMeasure μ] : Integrable f μ :=
    hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hl := ofReal_integral_eq_lintegral_ofReal (hi (returnLaw (epochRawLaw ν)))
    (Eventually.of_forall hf0)
  have hr := ofReal_integral_eq_lintegral_ofReal (hi (epochRawLaw ν)) (Eventually.of_forall hf0)
  have h := actual_weak_limit_return_lintegral_le D s ν hw f hc B hB hf hf0
  rw [← hl, ← hr] at h
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  simpa only [ENNReal.toReal_ofReal (integral_nonneg hf0)] using hreal

/-- Return mass conservation upgrades one-sided nonnegative inequalities to
literal return invariance. Both probabilities are proved actual-limit outputs. -/
theorem actual_weak_limit_literal_return_invariant (D : ℤ) (s : ℕ → ℕ) (ν : Measure RawState)
    [IsFiniteMeasure ν] (hw : WeakOccupationLimit D s ν) :
    returnLaw (epochRawLaw ν) = epochRawLaw ν := by
  let := actual_weak_limit_probability D s ν hw
  let := epochRawLaw_probability ν
  let := (actual_weak_limit_return_budget D s ν hw).2
  have hnonneg (f : RawState → ℝ) (hc : Continuous f) (B : ℝ) (hB : 0 ≤ B)
      (hf : ∀ z, |f z| ≤ B) (hf0 : ∀ z, 0 ≤ f z) :
      (∫ z, f z ∂returnLaw (epochRawLaw ν)) = ∫ z, f z ∂epochRawLaw ν := by
    have hle := actual_weak_limit_return_integral_le D s ν hw f hc B hB hf hf0
    have hg (z : RawState) : 0 ≤ B - f z := by linarith [(abs_le.mp (hf z)).2]
    have hgb (z : RawState) : |B - f z| ≤ B := by
      rw [abs_of_nonneg (hg z)]
      linarith [hf0 z]
    have hrev := actual_weak_limit_return_integral_le D s ν hw (fun z => B - f z)
      (continuous_const.sub hc) B hB hgb hg
    have hi (μ : Measure RawState) [IsFiniteMeasure μ] : Integrable f μ :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [integral_sub (integrable_const B) (hi _),
      integral_sub (integrable_const B) (hi _), integral_const, integral_const] at hrev
    simp only [probReal_univ, one_smul] at hrev
    linarith
  apply ext_of_forall_integral_eq_of_IsFiniteMeasure
  intro f
  let B : ℝ := ‖f‖
  have hb (z : RawState) : |f z| ≤ B := by simpa only [Real.norm_eq_abs] using f.norm_coe_le_norm z
  have hB : 0 ≤ B := norm_nonneg f
  have hg0 (z : RawState) : 0 ≤ f z + B := by linarith [(abs_le.mp (hb z)).1]
  have hgb (z : RawState) : |f z + B| ≤ 2 * B := by
    have ha := abs_add_le (f z) B
    rw [abs_of_nonneg hB] at ha
    linarith [hb z]
  have heq := hnonneg (fun z => f z + B) (f.continuous.add continuous_const)
    (2 * B) (by positivity) hgb hg0
  have hir : Integrable (f : RawState → ℝ) (returnLaw (epochRawLaw ν)) :=
    BoundedContinuousFunction.integrable (μ := returnLaw (epochRawLaw ν)) f
  have his : Integrable (f : RawState → ℝ) (epochRawLaw ν) :=
    BoundedContinuousFunction.integrable (μ := epochRawLaw ν) f
  rw [integral_add hir (integrable_const B),
    integral_add his (integrable_const B), integral_const, integral_const] at heq
  simp only [probReal_univ, one_smul] at heq
  linarith

end
end Collatz.N04ActualReturnInvariance
