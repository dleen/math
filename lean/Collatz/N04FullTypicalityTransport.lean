import Collatz.N04ActualTypicality
import Collatz.N04EpochResolvent

/-!
# Full bounded epoch observers under actual expected-count occupation

Continuous finite return powers approximate the complete literal return
powers. Their missing endpoint mass pays the approximation under actual
occupation, with the original signed startup offset retained. The limiting
Haar return law conserves this mass. Caps are fixed before the occupation
limit and removed afterward.
-/

namespace Collatz.N04FullTypicalityTransport

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter Function
open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04ClockTypicality
open Collatz.N04ClockControl Collatz.N04EpochOccupation
open Collatz.N04FiniteReturnContinuity Collatz.N04KilledEpochOccupation
open Collatz.N04OccupationConvergence Collatz.N04OccupationFC
open Collatz.N04ActualFixedCylinder Collatz.N04ActualTypicality
open Collatz.N04OccupationLimitStationarity Collatz.N04ActualReturnInvariance
open scoped ENNReal BigOperators Topology Classical ProbabilityTheory

local instance fullTypicalityMeasurableState : MeasurableSpace State := ⊤
local instance fullTypicalityMeasurableZ2 : MeasurableSpace Z2 := borel Z2
local instance fullTypicalityBorelZ2 : BorelSpace Z2 := ⟨rfl⟩
local instance fullEpochRaw_probability : IsProbabilityMeasure (epochRawLaw epochHaar) := by
  unfold epochRawLaw
  infer_instance
local instance fullReturn_finite : IsFiniteKernel literalReturnKernel :=
  ⟨1, by finiteness, literalReturnKernel_mass_le_one⟩
local instance capReturn_finite (H : ℕ) : IsFiniteKernel (finiteReturnKernel H) :=
  ⟨1, by finiteness, fun z => finiteReturnKernel_mass_le_one z H⟩

/-- Bounded measurable tests are integrable against every finite measure. -/
theorem bounded_integrable (μ : Measure RawState) [IsFiniteMeasure μ]
    (f : RawState → ℝ) (hm : Measurable f) (B : ℝ) (hb : ∀ z, |f z| ≤ B) :
    Integrable f μ := by
  apply Integrable.of_bound hm.aestronglyMeasurable B
  exact Eventually.of_forall (fun z => by simpa only [Real.norm_eq_abs] using hb z)

/-- Every literal power remains subprobability, including exceptional fibres. -/
theorem return_power_mass_le_one (κ : Kernel RawState RawState)
    (hκ : ∀ z, κ z univ ≤ 1) (ell : ℕ) (z : RawState) :
    (κ ^ ell) z univ ≤ 1 := by
  induction ell generalizing z with
  | zero => change (Measure.dirac z) univ ≤ 1; simp
  | succ ell ih =>
    rw [show ell+1 = 1+ell by omega, Kernel.pow_add κ 1 ell, pow_one,
      Kernel.comp_apply' _ _ _ MeasurableSet.univ]
    calc
      _ ≤ ∫⁻ _y, (1 : ℝ≥0∞) ∂(κ ^ ell) z := lintegral_mono hκ
      _ ≤ 1 := by simpa using ih z

local instance fullReturnPower_finite (ell : ℕ) : IsFiniteKernel (literalReturnKernel ^ ell) :=
  ⟨1, by finiteness, return_power_mass_le_one literalReturnKernel literalReturnKernel_mass_le_one ell⟩

local instance capReturnPower_finite (H ell : ℕ) : IsFiniteKernel ((finiteReturnKernel H) ^ ell) :=
  ⟨1, by finiteness, return_power_mass_le_one (finiteReturnKernel H)
    (fun z => finiteReturnKernel_mass_le_one z H) ell⟩

private theorem real_abs_sub_le (a b : ℝ) : |a-b| ≤ |a|+|b| := by
  simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le a 0 b

private theorem comp_le {κ κ' η η' : Kernel RawState RawState}
    (hκ : κ ≤ κ') (hη : η ≤ η') : η ∘ₖ κ ≤ η' ∘ₖ κ' := by
  intro z
  apply Measure.le_iff.mpr
  intro B hB
  rw [Kernel.comp_apply' _ _ _ hB, Kernel.comp_apply' _ _ _ hB]
  exact (lintegral_mono (fun y => hη y B)).trans (lintegral_mono' (hκ z) le_rfl)

/-- Each finite return power is literally a submeasure of the full power. -/
theorem finite_power_le_full (H ell : ℕ) :
    (finiteReturnKernel H) ^ ell ≤ literalReturnKernel ^ ell := by
  have hk : finiteReturnKernel H ≤ literalReturnKernel := by
    intro z
    apply Measure.le_iff.mpr
    intro B hB
    rw [finiteReturnKernel_eq_sum, literalReturnKernel, Kernel.sum_apply' _ _ hB]
    simpa only [sum_apply, sum_apply] using
      sum_le_tsum (Finset.range H)
  induction ell with
  | zero => exact le_rfl
  | succ ell ih => rw [pow_succ', pow_succ']; exact comp_le ih hk

/-- Real integration retains both signs of a bounded test. -/
theorem submeasure_reward_error (μ ν : Measure RawState) [IsFiniteMeasure μ]
    [IsFiniteMeasure ν] (hμν : μ ≤ ν) (f : RawState → ℝ) (hm : Measurable f)
    (B : ℝ) (_hB : 0 ≤ B) (hb : ∀ z, |f z| ≤ B) :
    |(∫ z, f z ∂ν) - ∫ z, f z ∂μ| ≤ B * (ν.real univ - μ.real univ) := by
  have hi := bounded_integrable ν f hm B hb
  have hj := hi.mono_measure hμν
  have hplus : 0 ≤ᵐ[ν] (fun z => B + f z) :=
    Eventually.of_forall (fun z => by
      change 0 ≤ B + f z
      linarith [(abs_le.mp (hb z)).1])
  have hminus : 0 ≤ᵐ[ν] (fun z => B - f z) :=
    Eventually.of_forall (fun z => by
      change 0 ≤ B - f z
      linarith [(abs_le.mp (hb z)).2])
  have hp := integral_mono_measure hμν hplus ((integrable_const B).add hi)
  have hn := integral_mono_measure hμν hminus ((integrable_const B).sub hi)
  rw [integral_add (integrable_const B) hj, integral_add (integrable_const B) hi] at hp
  rw [integral_sub (integrable_const B) hj, integral_sub (integrable_const B) hi] at hn
  simp only [integral_const, smul_eq_mul] at hp hn
  rw [abs_le]
  constructor <;> nlinarith

/-- Missing finite endpoint mass bounds the full observer error. -/
theorem fullEpochReward_finite_error (f : RawState → ℝ) (hm : Measurable f)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ z, |f z| ≤ B) (H ell : ℕ) (z : RawState) :
    |fullEpochReward f ell z - (∫ y, f y ∂((finiteReturnKernel H) ^ ell) z)| ≤
      B * (1 - (((finiteReturnKernel H) ^ ell) z).real univ) := by
  have he := submeasure_reward_error (((finiteReturnKernel H) ^ ell) z)
    ((literalReturnKernel ^ ell) z) (finite_power_le_full H ell z) f hm B hB hb
  have hmass : ((literalReturnKernel ^ ell) z).real univ ≤ 1 := by
    simpa only [measureReal_def, ENNReal.toReal_one] using
      ENNReal.toReal_mono (by finiteness)
        (return_power_mass_le_one literalReturnKernel literalReturnKernel_mass_le_one ell z)
  exact he.trans (mul_le_mul_of_nonneg_left (by linarith) hB)

/-- The literal complete epoch law obtained from actual occupation conserves
Haar-section probability; this is derived, not supplied. -/
theorem epochHaar_literal_invariant :
    literalReturnKernel ∘ₘ epochRawLaw epochHaar = epochRawLaw epochHaar := by
  have hw : WeakOccupationLimit 0 id epochHaar :=
    ⟨tendsto_id, fun f hf => actual_occupation_continuous_limit 0 f hf⟩
  rw [← returnLaw_eq_literalReturnKernel]
  exact actual_weak_limit_literal_return_invariant 0 id epochHaar hw

theorem epochHaar_return_power_invariant (ell : ℕ) :
    (literalReturnKernel ^ ell) ∘ₘ epochRawLaw epochHaar = epochRawLaw epochHaar := by
  induction ell with
  | zero =>
    change Kernel.id ∘ₘ epochRawLaw epochHaar = epochRawLaw epochHaar
    exact Measure.id_comp
  | succ ell ih =>
    rw [show ell+1 = 1+ell by omega, Kernel.pow_add _ 1 ell, pow_one,
      ← Measure.comp_assoc, ih, epochHaar_literal_invariant]

/-- The actual odd chart converges weakly to product Haar for each original
signed initial offset. -/
theorem actual_chart_continuous_limit (D : ℤ) (f : RawState → ℝ) (hf : Continuous f) :
    Tendsto (fun m => ∫ z, f z ∂chartOccupation D m) atTop
      (𝓝 (∫ z, f z ∂rawHaar)) := by
  have ht := actual_occupation_continuous_limit D (f ∘ oddDecode)
    (hf.comp continuous_oddDecode)
  have heq (m : ℕ) : (∫ z, f z ∂chartOccupation D m) =
      ∫ z, f (oddDecode z) ∂Collatz.N04ExcursionProcess.normalizedEpochOccupation ⟨1, D⟩ m := by
    rw [chartOccupation_eq_oddChartOccupation, oddChartOccupation]
    exact integral_map_of_stronglyMeasurable continuous_oddDecode.measurable hf.stronglyMeasurable
  have htarget : (∫ z, f (oddDecode z) ∂epochHaar) = ∫ z, f z ∂rawHaar := by
    rw [← integral_map_of_stronglyMeasurable continuous_oddDecode.measurable hf.stronglyMeasurable,
      oddDecode_epochHaar]
  simpa only [heq, htarget, Function.comp_def] using ht

/-- Exact chart-to-section pushforward. -/
theorem chartEmbed_rawHaar :
    Measure.map (epochEmbed ∘ oddChart) rawHaar = epochRawLaw epochHaar := by
  have hm : Measurable (fun x : Z2 => 2 * x + 1) := by fun_prop
  have hc : Measurable oddChart := measurable_id.prodMap hm
  have hmap := Measure.map_prod_map Collatz.ShortcutPair.haar Collatz.ShortcutPair.haar measurable_id hm
  rw [Measure.map_id] at hmap
  rw [epochRawLaw, epochHaar, rawHaar, ← Measure.map_map continuous_epochEmbed.measurable hc]
  congr 1
  exact hmap.symm


private theorem finiteReward_add (f g : RawState → ℝ) (H : ℕ) (z : RawState) :
    finiteReturnReward (fun y => f y + g y) H z =
      finiteReturnReward f H z + finiteReturnReward g H z := by
  induction H generalizing z with
  | zero => simp [finiteReturnReward]
  | succ H ih =>
    by_cases h0 : raw0 z ∈ epochSection <;> by_cases h1 : raw1 z ∈ epochSection <;>
      simp only [finiteReturnReward, rawOperator, returnGate, h0, h1, ite_true, ite_false, ih] <;> ring

private theorem finiteReward_const_mul (f : RawState → ℝ) (c : ℝ) (H : ℕ) (z : RawState) :
    finiteReturnReward (fun y => c * f y) H z = c * finiteReturnReward f H z := by
  induction H generalizing z with
  | zero => simp [finiteReturnReward]
  | succ H ih =>
    by_cases h0 : raw0 z ∈ epochSection <;> by_cases h1 : raw1 z ∈ epochSection <;>
      simp only [finiteReturnReward, rawOperator, returnGate, h0, h1, ite_true, ite_false, ih] <;> ring

private theorem finiteRewardENN_measurable (f : RawState → ℝ≥0∞) (hf : Measurable f) (H : ℕ) :
    Measurable (finiteReturnRewardENN f H) := by
  induction H with
  | zero => exact measurable_const
  | succ H ih =>
    have hg : Measurable (returnGate f (finiteReturnRewardENN f H)) :=
      hf.ite measurableSet_epochSection ih
    exact (measurable_const.mul (hg.comp continuous_raw0.measurable)).add
      (measurable_const.mul (hg.comp continuous_raw1.measurable))

private theorem finiteKernel_lintegral (f : RawState → ℝ≥0∞) (hf : Measurable f)
    (H : ℕ) (z : RawState) :
    (∫⁻ y, f y ∂finiteReturnKernel H z) = finiteReturnRewardENN f H z := by
  induction H generalizing z with
  | zero => simp [finiteReturnKernel, finiteReturnRewardENN]
  | succ H ih =>
    change (∫⁻ y, f y ∂(terminalKernel z +
      (finiteReturnKernel H ∘ₖ killedKernel) z)) = _
    rw [lintegral_add_measure, Kernel.lintegral_comp _ _ _ hf]
    simp_rw [ih]
    rw [terminalKernel, killedKernel, Kernel.restrict_apply, Kernel.restrict_apply,
      ← lintegral_indicator measurableSet_epochSection,
      ← lintegral_indicator measurableSet_epochSection.compl,
      lintegral_rawKernel, lintegral_rawKernel]
    by_cases h0 : raw0 z ∈ epochSection <;> by_cases h1 : raw1 z ∈ epochSection <;>
      simp [finiteReturnRewardENN, returnGate, h0, h1, add_comm]

/-- The finite raw observer equals its literal kernel integral for arbitrary
bounded measurable tests, not only continuous tests. -/
theorem integral_finiteReturnKernel (f : RawState → ℝ) (hm : Measurable f)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ z, |f z| ≤ B) (H : ℕ) (z : RawState) :
    (∫ y, f y ∂finiteReturnKernel H z) = finiteReturnReward f H z := by
  have hnonneg (g : RawState → ℝ) (hg : Measurable g) (C : ℝ)
      (hgb : ∀ y, |g y| ≤ C) (hg0 : ∀ y, 0 ≤ g y) :
      (∫ y, g y ∂finiteReturnKernel H z) = finiteReturnReward g H z := by
    have hr := ofReal_integral_eq_lintegral_ofReal
      (bounded_integrable (finiteReturnKernel H z) g hg C hgb) (Eventually.of_forall hg0)
    rw [finiteKernel_lintegral _ hg.ennreal_ofReal,
      ← ofReal_finiteReturnReward hg0 H z] at hr
    have heq := congrArg ENNReal.toReal hr
    rw [ENNReal.toReal_ofReal (integral_nonneg hg0),
      ENNReal.toReal_ofReal (finiteReturnReward_nonneg hg0 H z)] at heq
    exact heq
  have hg0 (y : RawState) : 0 ≤ f y + B := by linarith [(abs_le.mp (hb y)).1]
  have hgb (y : RawState) : |f y + B| ≤ 2 * B := by
    have h := abs_add_le (f y) B
    rw [abs_of_nonneg hB] at h
    linarith [hb y]
  have hs := hnonneg (fun y => f y + B) (hm.add measurable_const) (2 * B) hgb hg0
  have hc := hnonneg (fun _ => B) measurable_const B
    (fun _ => by rw [abs_of_nonneg hB]) (fun _ => hB)
  rw [integral_add (bounded_integrable _ f hm B hb) (integrable_const B),
    finiteReward_add] at hs
  linarith

/-- Every bounded complete first-return reward is the limit of the same
finite physical-clock observer. -/
theorem finiteReturnReward_full_limit (f : RawState → ℝ) (hm : Measurable f)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ z, |f z| ≤ B) (z : RawState) :
    Tendsto (fun H => finiteReturnReward f H z) atTop
      (𝓝 (∫ y, f y ∂literalReturnKernel z)) := by
  have hi := bounded_integrable (literalReturnKernel z) f hm B hb
  rw [literalReturnKernel, Kernel.sum_apply] at hi
  have ht := (hasSum_integral_measure hi).summable.tendsto_sum_tsum_nat
  have heq (H : ℕ) : (∑ n ∈ Finset.range H,
      ∫ y, f y ∂(terminalKernel ∘ₖ (killedKernel ^ n)) z) = finiteReturnReward f H z := by
    rw [← integral_finsetSum_measure (fun n _ => hi.mono_measure (Measure.le_sum _ n))]
    rw [← sum_apply, ← finiteReturnKernel_eq_sum]
    exact integral_finiteReturnKernel f hm B hB hb H z
  have htarget : (∑' n, ∫ y, f y ∂(terminalKernel ∘ₖ (killedKernel ^ n)) z) =
      ∫ y, f y ∂literalReturnKernel z := by
    rw [literalReturnKernel, Kernel.sum_apply, integral_sum_measure hi]
  simpa only [heq, htarget] using ht

/-- Signed finite per-interval approximations are continuous. -/
theorem intervalCappedReward_continuous (f : RawState → ℝ) (hf : Continuous f)
    (H ell : ℕ) : Continuous (intervalCappedReward f H ell) := by
  induction ell with
  | zero => exact hf
  | succ ell ih => exact continuous_finiteReturnReward ih H

theorem intervalCappedReward_abs_le (f : RawState → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ z, |f z| ≤ B) (H ell : ℕ) (z : RawState) :
    |intervalCappedReward f H ell z| ≤ B := by
  induction ell generalizing z with
  | zero => exact hb z
  | succ ell ih => exact finiteReturnReward_abs_le hB ih H z

/-- Per-interval finite recursion is exactly the finite literal return power. -/
theorem intervalCappedReward_integral (f : RawState → ℝ) (hf : Continuous f)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ z, |f z| ≤ B) (H ell : ℕ) (z : RawState) :
    intervalCappedReward f H ell z = ∫ y, f y ∂((finiteReturnKernel H) ^ ell) z := by
  induction ell generalizing z with
  | zero => change f z = ∫ y, f y ∂Measure.dirac z; simp
  | succ ell ih =>
    rw [intervalCappedReward,
      ← integral_finiteReturnKernel _ (intervalCappedReward_continuous f hf H ell).measurable
        B hB (intervalCappedReward_abs_le f B hB hb H ell), Kernel.pow_add _ ell 1, pow_one,
      Kernel.integral_comp (bounded_integrable _ f hf.measurable B hb)]
    apply integral_congr_ae
    exact Eventually.of_forall (fun y => ih y)


/-- The real finite power mass is a continuous observer. -/
theorem continuous_finite_power_mass (H ell : ℕ) :
    Continuous (fun z => (((finiteReturnKernel H) ^ ell) z).real univ) := by
  have heq (z : RawState) : (((finiteReturnKernel H) ^ ell) z).real univ =
      intervalCappedReward (fun _ => 1) H ell z := by
    rw [intervalCappedReward_integral _ continuous_const 1 (by norm_num)
      (fun _ => by norm_num), integral_const]
    simp
  simp_rw [heq]
  exact intervalCappedReward_continuous _ continuous_const H ell

/-- Invariant Haar endpoint mass is recovered after the fixed cap is removed. -/
theorem finite_power_Haar_mass_limit (ell : ℕ) :
    Tendsto (fun H => ∫ z, (((finiteReturnKernel H) ^ ell)
      (epochEmbed (oddChart z))).real univ ∂rawHaar) atTop (𝓝 1) := by
  have hc : Continuous (epochEmbed ∘ oddChart) :=
    continuous_epochEmbed.comp (continuous_fst.prodMk
      ((continuous_const.mul continuous_snd).add continuous_const))
  have hm (H : ℕ) : AEStronglyMeasurable
      (fun z => (((finiteReturnKernel H) ^ ell) (epochEmbed (oddChart z))).real univ) rawHaar :=
    ((continuous_finite_power_mass H ell).comp hc).aestronglyMeasurable
  have hb (H : ℕ) (z : RawState) :
      ‖(((finiteReturnKernel H) ^ ell) (epochEmbed (oddChart z))).real univ‖ ≤ 1 := by
    rw [Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg]
    simpa only [measureReal_def, ENNReal.toReal_one] using
      ENNReal.toReal_mono (by finiteness)
        (return_power_mass_le_one (finiteReturnKernel H)
          (fun y => finiteReturnKernel_mass_le_one y H) ell _)
  have ht := tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) hm
    (integrable_const 1) (fun H => Eventually.of_forall (hb H))
    (Eventually.of_forall (fun z =>
      (ENNReal.tendsto_toReal (measure_ne_top ((literalReturnKernel ^ ell)
        (epochEmbed (oddChart z))) univ)).comp
          (finite_return_power_mass_limit ell (epochEmbed (oddChart z)))))
  have htarget : (∫ z, ((literalReturnKernel ^ ell) (epochEmbed (oddChart z))).real univ
      ∂rawHaar) = 1 := by
    have hmeas : Measurable (fun z => ((literalReturnKernel ^ ell) z univ).toReal) :=
      (Kernel.measurable_coe _ MeasurableSet.univ).ennreal_toReal
    change (∫ z, (fun y : RawState => ((literalReturnKernel ^ ell) y univ).toReal)
      ((epochEmbed ∘ oddChart) z) ∂rawHaar) = 1
    rw [← integral_map_of_stronglyMeasurable hc.measurable hmeas.stronglyMeasurable,
      chartEmbed_rawHaar]
    have heq : (∫⁻ z, (literalReturnKernel ^ ell) z univ ∂epochRawLaw epochHaar) = 1 := by
      rw [← Measure.bind_apply MeasurableSet.univ (Kernel.aemeasurable _),
        epochHaar_return_power_invariant, measure_univ]
    have hr := integral_toReal (μ := epochRawLaw epochHaar)
      (Kernel.measurable_coe _ MeasurableSet.univ).aemeasurable
      (Eventually.of_forall (fun z => measure_lt_top ((literalReturnKernel ^ ell) z) univ))
    rw [heq, ENNReal.toReal_one] at hr
    exact hr
  change Tendsto (fun H => ∫ z, (((finiteReturnKernel H)^ell)
    (epochEmbed (oddChart z))).real univ ∂rawHaar) atTop
      (𝓝 (∫ z, ((literalReturnKernel ^ ell) (epochEmbed (oddChart z))).real univ ∂rawHaar)) at ht
  rw [htarget] at ht
  exact ht

/-- Haar offset-centering, always against the original level coordinate. -/
def centeredObserver (f : RawState → ℝ) (z : RawState) : ℝ :=
  |f z| - ∫ y : Z2, |f (z.1, y)| ∂Collatz.ShortcutPair.haar

private theorem offset_integral_continuous (f : RawState → ℝ) (hf : Continuous f) :
    Continuous (fun J : Z2 => ∫ y : Z2, f (J, y) ∂Collatz.ShortcutPair.haar) := by
  simpa only [Measure.restrict_univ] using
    continuous_parametric_integral_of_continuous (f := fun J y => f (J,y)) hf isCompact_univ

theorem offset_integral_measurable (f : RawState → ℝ) (hf : Measurable f) :
    Measurable (fun J : Z2 => ∫ y : Z2, f (J, y) ∂Collatz.ShortcutPair.haar) :=
  hf.stronglyMeasurable.integral_prod_right'.measurable

theorem offset_integral_abs_le (f : RawState → ℝ) (hf : Measurable f)
    (B : ℝ) (_hB : 0 ≤ B) (hb : ∀ z, |f z| ≤ B) (J : Z2) :
    |∫ y : Z2, f (J, y) ∂Collatz.ShortcutPair.haar| ≤ B := by
  have hi : Integrable (fun y : Z2 => f (J, y)) Collatz.ShortcutPair.haar := by
    apply Integrable.of_bound ((hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) B
    exact Eventually.of_forall (fun y => by simpa only [Real.norm_eq_abs, Function.comp_def, id_eq] using hb (J,y))
  calc
    _ ≤ ∫ y : Z2, |f (J,y)| ∂Collatz.ShortcutPair.haar := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun y : Z2 => f (J,y))
    _ ≤ ∫ _y : Z2, B ∂Collatz.ShortcutPair.haar :=
      integral_mono (by simpa only [Real.norm_eq_abs] using hi.norm) (integrable_const B)
        (fun y => hb (J,y))
    _ = B := by simp

theorem centeredObserver_measurable (f : RawState → ℝ) (hf : Measurable f) :
    Measurable (centeredObserver f) :=
  hf.abs.sub ((offset_integral_measurable _ hf.abs).comp measurable_fst)

private theorem centeredObserver_continuous (f : RawState → ℝ) (hf : Continuous f) :
    Continuous (centeredObserver f) :=
  hf.abs.sub ((offset_integral_continuous _ hf.abs).comp continuous_fst)

theorem centeredObserver_abs_le (f : RawState → ℝ) (hf : Measurable f)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ z, |f z| ≤ B) (z : RawState) :
    |centeredObserver f z| ≤ 2 * B := by
  unfold centeredObserver
  have h := real_abs_sub_le (|f z|) (∫ y : Z2, |f (z.1,y)| ∂Collatz.ShortcutPair.haar)
  have hi := offset_integral_abs_le (fun y => |f y|) hf.abs B hB
    (fun y => by simpa only [abs_abs] using hb y) z.1
  calc
    |centeredObserver f z| ≤ |f z| +
        |∫ y : Z2, |f (z.1, y)| ∂Collatz.ShortcutPair.haar| := by
          simpa only [centeredObserver, abs_abs] using h
    _ ≤ B + B := add_le_add (hb z) hi
    _ = 2 * B := by ring

private theorem centeredObserver_Haar_integral (f : RawState → ℝ) (hf : Measurable f)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ z, |f z| ≤ B) :
    (∫ z, centeredObserver f z ∂rawHaar) = 0 := by
  have hi := bounded_integrable rawHaar (centeredObserver f)
    (centeredObserver_measurable f hf) (2 * B) (centeredObserver_abs_le f hf B hB hb)
  rw [rawHaar, integral_prod _ hi]
  have hz (J : Z2) : (∫ y : Z2, centeredObserver f (J,y) ∂Collatz.ShortcutPair.haar) = 0 := by
    have hiJ : Integrable (fun y : Z2 => |f (J,y)|) Collatz.ShortcutPair.haar := by
      apply Integrable.of_bound ((hf.abs.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) B
      exact Eventually.of_forall (fun y => by
        simpa only [Real.norm_eq_abs, abs_abs, Function.comp_def, id_eq] using hb (J,y))
    change (∫ y : Z2, |f (J,y)| - (∫ t : Z2, |f (J,t)| ∂Collatz.ShortcutPair.haar)
      ∂Collatz.ShortcutPair.haar) = 0
    rw [integral_sub hiJ (integrable_const _)]
    simp
  simp_rw [hz]
  simp

/-- Missing mass is a continuous, nonnegative envelope with vanishing Haar
mean. This packages each finite lag separately before any occupation limit. -/
def powerMissingMass (H ell : ℕ) (z : RawState) : ℝ :=
  1 - (((finiteReturnKernel H) ^ ell) (epochEmbed (oddChart z))).real univ

private theorem powerMissingMass_continuous (H ell : ℕ) : Continuous (powerMissingMass H ell) :=
  continuous_const.sub ((continuous_finite_power_mass H ell).comp
    (continuous_epochEmbed.comp (continuous_fst.prodMk
      ((continuous_const.mul continuous_snd).add continuous_const))))

private theorem powerMissingMass_nonneg (H ell : ℕ) (z : RawState) :
    0 ≤ powerMissingMass H ell z := by
  unfold powerMissingMass
  have h := ENNReal.toReal_mono (by finiteness)
    (return_power_mass_le_one (finiteReturnKernel H)
      (fun y => finiteReturnKernel_mass_le_one y H) ell (epochEmbed (oddChart z)))
  simpa only [measureReal_def, ENNReal.toReal_one, sub_nonneg] using h

private theorem powerMissingMass_le_one (H ell : ℕ) (z : RawState) :
    powerMissingMass H ell z ≤ 1 := by
  unfold powerMissingMass
  linarith [measureReal_nonneg (μ := ((finiteReturnKernel H)^ell) (epochEmbed (oddChart z))) (s := univ)]

private theorem powerMissingMass_mean_limit (ell : ℕ) :
    Tendsto (fun H => ∫ z, powerMissingMass H ell z ∂rawHaar) atTop (𝓝 0) := by
  have heq (H : ℕ) : (∫ z, powerMissingMass H ell z ∂rawHaar) =
      1 - ∫ z, (((finiteReturnKernel H)^ell) (epochEmbed (oddChart z))).real univ ∂rawHaar := by
    have hchart : Continuous oddChart := by unfold oddChart; fun_prop
    have hc := (continuous_finite_power_mass H ell).comp (continuous_epochEmbed.comp hchart)
    have hi : Integrable (fun z => (((finiteReturnKernel H)^ell)
        (epochEmbed (oddChart z))).real univ) rawHaar :=
      hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hs := integral_sub (integrable_const (1 : ℝ)) hi
    change (∫ z, 1 - (((finiteReturnKernel H)^ell) (epochEmbed (oddChart z))).real univ
      ∂rawHaar) = (∫ _z : RawState, (1 : ℝ) ∂rawHaar) -
        ∫ z, (((finiteReturnKernel H)^ell) (epochEmbed (oddChart z))).real univ ∂rawHaar at hs
    simp only [powerMissingMass]
    rw [hs]
    simp
  simpa only [heq, sub_self] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub (finite_power_Haar_mass_limit ell)


/-- Complete powers of a bounded measurable reward retain measurability. -/
theorem fullEpochReward_measurable (f : RawState → ℝ) (hf : Measurable f) (ell : ℕ) :
    Measurable (fullEpochReward f ell) := hf.stronglyMeasurable.integral_kernel.measurable

theorem fullEpochReward_abs_le (f : RawState → ℝ) (hf : Measurable f)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ z, |f z| ≤ B) (ell : ℕ) (z : RawState) :
    |fullEpochReward f ell z| ≤ B := by
  have hi := bounded_integrable ((literalReturnKernel ^ ell) z) f hf B hb
  have hmass : ((literalReturnKernel ^ ell) z).real univ ≤ 1 := by
    simpa only [measureReal_def, ENNReal.toReal_one] using
      ENNReal.toReal_mono (by finiteness)
        (return_power_mass_le_one literalReturnKernel literalReturnKernel_mass_le_one ell z)
  calc
    _ ≤ ∫ y, |f y| ∂(literalReturnKernel ^ ell) z := by
      simpa only [fullEpochReward, Real.norm_eq_abs] using norm_integral_le_integral_norm f
    _ ≤ ∫ _y, B ∂(literalReturnKernel ^ ell) z :=
      integral_mono (by simpa only [Real.norm_eq_abs] using hi.norm) (integrable_const B) hb
    _ = ((literalReturnKernel ^ ell) z).real univ * B := by simp [smul_eq_mul]
    _ ≤ B := by nlinarith

/-- The signed full observer uses exactly the literal first-return operator. -/
theorem fullEpochReward_succ (f : RawState → ℝ) (hf : Measurable f)
    (B : ℝ) (_hB : 0 ≤ B) (hb : ∀ z, |f z| ≤ B) (ell : ℕ) (z : RawState) :
    fullEpochReward f (ell + 1) z =
      ∫ y, fullEpochReward f ell y ∂literalReturnKernel z := by
  unfold fullEpochReward
  rw [Kernel.pow_add _ ell 1, pow_one, Kernel.integral_comp (bounded_integrable _ f hf B hb)]

/-- Interior integer restart is the complete literal compact return for
bounded measurable rewards. All raw caps agree before their common limit. -/
theorem restartIntegral_full_compact (f : RawState → ℝ) (hf : Measurable f)
    (B : ℝ) (hB : 0 ≤ B) (hb : ∀ z, |f z| ≤ B)
    (p : State) (hp : Collatz.N04ExcursionProcess.integerEpoch p) (hs : 1 < p.level) :
    Collatz.N04ActualEpochDefect.restartIntegral (f ∘ rawEmbed) p =
      ∫ y, f y ∂literalReturnKernel (rawEmbed p) := by
  have hi := Collatz.N04FullStateReturnExtraction.finiteFullNextEpoch_tendsto_restartIntegral
    hB (fun q => hb (rawEmbed q)) p hp
  have hc := (finiteReturnReward_full_limit f hf B hB hb (rawEmbed p)).comp
    (tendsto_add_atTop_nat 1)
  have heq (H : ℕ) := Collatz.N04FiniteReturnComparison.finiteFullNextEpoch_compact_interior f H p hs
  have ht : Tendsto (fun H => finiteReturnReward f (H+1) (rawEmbed p)) atTop
      (𝓝 (Collatz.N04ActualEpochDefect.restartIntegral (f ∘ rawEmbed) p)) := by
    apply hi.congr'
    exact Eventually.of_forall heq
  change Tendsto (fun H => finiteReturnReward f (H+1) (rawEmbed p)) atTop _ at hc
  exact tendsto_nhds_unique ht hc

/-- Source high-level equality with the actual killed epoch resolvent. The
level-one boundary reward is excluded by the strict finite-lag domain. -/
theorem Qpow_cappedBias_full (k ell : ℕ) (p : State)
    (hp : Collatz.N04ExcursionProcess.integerEpoch p) (hs : 2 * ell + 1 < p.level) :
    Collatz.N04EpochResolvent.Qpow (Collatz.N04EpochResolvent.cappedEpochBias k) ell p =
      fullEpochReward (cappedBias k) ell (rawEmbed p) := by
  induction ell generalizing p with
  | zero =>
    rw [Collatz.N04EpochResolvent.Qpow, fullEpochReward, pow_zero]
    change _ = ∫ y, cappedBias k y ∂Measure.dirac (rawEmbed p)
    rw [integral_dirac]
    exact Collatz.N04EpochResolvent.cappedEpochBias_interior k p hp (by omega)
  | succ ell ih =>
    rw [Collatz.N04EpochResolvent.Qpow, Collatz.N04EpochResolvent.Q, ite_eq_left hp]
    change (∫ q, Collatz.N04EpochResolvent.Qpow
      (Collatz.N04EpochResolvent.cappedEpochBias k) ell q
        ∂Collatz.N04EpochRestartLaw.epochStateLaw p 1) = _
    have heq : (∫ q, Collatz.N04EpochResolvent.Qpow
        (Collatz.N04EpochResolvent.cappedEpochBias k) ell q
          ∂Collatz.N04EpochRestartLaw.epochStateLaw p 1) =
        Collatz.N04ActualEpochDefect.restartIntegral
          ((fullEpochReward (cappedBias k) ell) ∘ rawEmbed) p := by
      apply integral_congr_ae
      filter_upwards [Collatz.N04EpochLevelLaw.epochStateLaw_ae_epoch p 1,
        Collatz.N04EpochResolvent.next_epoch_level_drop_le_two p hp] with q hq hlevel
      exact ih q hq (by omega)
    rw [heq, restartIntegral_full_compact _
      (fullEpochReward_measurable _ (cappedBias_precision k).continuous.measurable ell)
      ((k : ℝ) + 1) (by positivity)
      (fullEpochReward_abs_le _ (cappedBias_precision k).continuous.measurable
        _ (by positivity) (cappedBias_abs_le k) ell) p hp (by omega)]
    exact (fullEpochReward_succ _ (cappedBias_precision k).continuous.measurable
      ((k : ℝ) + 1) (by positivity) (cappedBias_abs_le k) ell (rawEmbed p)).symm

/-- Exact Cesaro observer compatibility above the source's fixed lag strip. -/
theorem epochCesaro_cappedBias_full (k L : ℕ) (p : State)
    (hp : Collatz.N04ExcursionProcess.integerEpoch p) (hs : 4 * L + 1 < p.level) :
    Collatz.N04EpochResolvent.epochCesaro (Collatz.N04EpochResolvent.cappedEpochBias k) L p =
      fullCesaroBias k L (rawEmbed p) := by
  unfold Collatz.N04EpochResolvent.epochCesaro fullCesaroBias
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  exact Qpow_cappedBias_full k (L+i) p hp (by have := Finset.mem_range.mp hi; omega)


private theorem slice_integrable (f : RawState → ℝ) (hf : Measurable f)
    (B : ℝ) (hb : ∀ z, |f z| ≤ B) (J : Z2) :
    Integrable (fun y : Z2 => f (J,y)) Collatz.ShortcutPair.haar := by
  apply Integrable.of_bound ((hf.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable) B
  exact Eventually.of_forall (fun y => by simpa only [Real.norm_eq_abs, Function.comp_def, id_eq] using hb (J,y))

private theorem centered_error (f g e : RawState → ℝ) (hf : Measurable f)
    (hg : Measurable g) (he : Measurable e) (B : ℝ) (_hB : 0 ≤ B)
    (hfb : ∀ z, |f z| ≤ B) (hgb : ∀ z, |g z| ≤ B)
    (he0 : ∀ z, 0 ≤ e z) (he1 : ∀ z, e z ≤ 1)
    (herr : ∀ z, |f z - g z| ≤ B * e z) (z : RawState) :
    |centeredObserver f z - centeredObserver g z| ≤
      B * (e z + ∫ y : Z2, e (z.1,y) ∂Collatz.ShortcutPair.haar) := by
  have hfe := slice_integrable (fun y => |f y|) hf.abs B
    (fun y => by simpa only [abs_abs] using hfb y) z.1
  have hge := slice_integrable (fun y => |g y|) hg.abs B
    (fun y => by simpa only [abs_abs] using hgb y) z.1
  have heb : ∀ y, |e y| ≤ 1 := fun y => by rw [abs_of_nonneg (he0 y)]; exact he1 y
  have hei := slice_integrable e he 1 heb z.1
  have hcond : |(∫ y : Z2, |f (z.1,y)| ∂Collatz.ShortcutPair.haar) -
      ∫ y : Z2, |g (z.1,y)| ∂Collatz.ShortcutPair.haar| ≤
      B * ∫ y : Z2, e (z.1,y) ∂Collatz.ShortcutPair.haar := by
    rw [← integral_sub hfe hge, ← integral_const_mul]
    calc
      _ ≤ ∫ y : Z2, |(|f (z.1,y)| - |g (z.1,y)|)| ∂Collatz.ShortcutPair.haar := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun y : Z2 => |f (z.1,y)| - |g (z.1,y)|)
      _ ≤ ∫ y : Z2, B * e (z.1,y) ∂Collatz.ShortcutPair.haar :=
        integral_mono (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hfe.sub hge).norm)
          (hei.const_mul B) (fun y => (abs_abs_sub_abs_le_abs_sub _ _).trans (herr (z.1,y)))
  have halg : centeredObserver f z - centeredObserver g z =
      (|f z| - |g z|) - ((∫ y : Z2, |f (z.1,y)| ∂Collatz.ShortcutPair.haar) -
        ∫ y : Z2, |g (z.1,y)| ∂Collatz.ShortcutPair.haar) := by unfold centeredObserver; ring
  rw [halg]
  have hp : |(|f z| - |g z|)| ≤ B * e z :=
    (abs_abs_sub_abs_le_abs_sub (f z) (g z)).trans (herr z)
  have hq : |(∫ y : Z2, |f (z.1, y)| ∂Collatz.ShortcutPair.haar) -
      ∫ y : Z2, |g (z.1, y)| ∂Collatz.ShortcutPair.haar| ≤
      B * ∫ y : Z2, e (z.1, y) ∂Collatz.ShortcutPair.haar := hcond
  calc
    |(|f z| - |g z|) - ((∫ y : Z2, |f (z.1,y)| ∂Collatz.ShortcutPair.haar) -
        ∫ y : Z2, |g (z.1,y)| ∂Collatz.ShortcutPair.haar)| ≤
        |(|f z| - |g z|)| +
          |(∫ y : Z2, |f (z.1, y)| ∂Collatz.ShortcutPair.haar) -
            ∫ y : Z2, |g (z.1, y)| ∂Collatz.ShortcutPair.haar| :=
      real_abs_sub_le _ _
    _ ≤ B * e z + B * ∫ y : Z2, e (z.1, y) ∂Collatz.ShortcutPair.haar :=
      add_le_add hp hq
    _ = _ := by ring

private theorem envelope_Haar_integral (e : RawState → ℝ) (he : Continuous e)
    (B : ℝ) : (∫ z, B * (e z + ∫ y : Z2, e (z.1,y) ∂Collatz.ShortcutPair.haar) ∂rawHaar) =
      2 * B * ∫ z, e z ∂rawHaar := by
  have hei : Integrable e rawHaar :=
    he.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hc : Continuous (fun z : RawState => ∫ y : Z2, e (z.1,y) ∂Collatz.ShortcutPair.haar) :=
    (offset_integral_continuous e he).comp continuous_fst
  have heJ : (∫ z : RawState, (∫ y : Z2, e (z.1,y) ∂Collatz.ShortcutPair.haar) ∂rawHaar) =
      ∫ z, e z ∂rawHaar := by
    rw [rawHaar, integral_prod _
      (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
      integral_prod _ hei]
    simp
  rw [integral_const_mul, integral_add hei
    (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)), heJ]
  ring

/-- Bounded measurable observers with concrete continuous approximations
and vanishing missing mass pass through the actual occupation limit. -/
theorem centered_transport_of_missing_mass (D : ℤ) (f : RawState → ℝ) (hf : Measurable f)
    (g e : ℕ → RawState → ℝ) (B : ℝ) (hB : 0 ≤ B)
    (hfb : ∀ z, |f z| ≤ B) (hg : ∀ H, Continuous (g H))
    (hgb : ∀ H z, |g H z| ≤ B) (he : ∀ H, Continuous (e H))
    (he0 : ∀ H z, 0 ≤ e H z) (he1 : ∀ H z, e H z ≤ 1)
    (herr : ∀ H z, |f z - g H z| ≤ B * e H z)
    (hem : Tendsto (fun H => ∫ z, e H z ∂rawHaar) atTop (𝓝 0)) :
    Tendsto (fun m => ∫ z, centeredObserver f z ∂chartOccupation D m) atTop (𝓝 0) := by
  have ht : Tendsto (fun H => 2 * B * ∫ z, e H z ∂rawHaar) atTop (𝓝 0) := by
    simpa only [mul_zero] using hem.const_mul (2 * B)
  refine Metric.tendsto_atTop.2 (fun ε hε => ?_)
  obtain ⟨H, hH⟩ := (ht.eventually_lt_const (by linarith : (0 : ℝ) < ε / 4)).exists
  let envelope : RawState → ℝ := fun z => B * (e H z +
    ∫ y : Z2, e H (z.1,y) ∂Collatz.ShortcutPair.haar)
  have hc : Continuous envelope := continuous_const.mul
    ((he H).add ((offset_integral_continuous _ (he H)).comp continuous_fst))
  have hev := actual_chart_continuous_limit D envelope hc
  rw [envelope_Haar_integral _ (he H) B] at hev
  have hgv := actual_chart_continuous_limit D (centeredObserver (g H))
    (centeredObserver_continuous _ (hg H))
  rw [centeredObserver_Haar_integral _ (hg H).measurable B hB (hgb H)] at hgv
  have hga := hgv.abs
  simp only [abs_zero] at hga
  have hb (m : ℕ) : |(∫ z, centeredObserver f z ∂chartOccupation D m) -
      ∫ z, centeredObserver (g H) z ∂chartOccupation D m| ≤
      ∫ z, envelope z ∂chartOccupation D m := by
    have hi := bounded_integrable (chartOccupation D m) (centeredObserver f)
      (centeredObserver_measurable f hf) (2 * B) (centeredObserver_abs_le f hf B hB hfb)
    have hj : Integrable (centeredObserver (g H)) (chartOccupation D m) :=
      (centeredObserver_continuous _ (hg H)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hi hj]
    calc
      _ ≤ ∫ z, |centeredObserver f z - centeredObserver (g H) z| ∂chartOccupation D m := by
        simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (fun z => centeredObserver f z - centeredObserver (g H) z)
      _ ≤ ∫ z, envelope z ∂chartOccupation D m :=
        integral_mono (by simpa only [Real.norm_eq_abs, Pi.sub_apply] using (hi.sub hj).norm)
          (hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
            (centered_error f (g H) (e H) hf (hg H).measurable (he H).measurable B hB
              hfb (hgb H) (he0 H) (he1 H) (herr H))
  obtain ⟨N, hN⟩ := eventually_atTop.mp
    ((hev.eventually_lt_const (by linarith : 2 * B * (∫ z, e H z ∂rawHaar) < ε / 2)).and
      (hga.eventually_lt_const (by linarith : (0 : ℝ) < ε / 2)))
  refine ⟨N, fun m hm => ?_⟩
  have hen := (hN m hm).1
  have hgn := (hN m hm).2
  have ha := abs_add_le ((∫ z, centeredObserver f z ∂chartOccupation D m) -
      ∫ z, centeredObserver (g H) z ∂chartOccupation D m)
        (∫ z, centeredObserver (g H) z ∂chartOccupation D m)
  rw [sub_add_cancel] at ha
  simpa only [Real.dist_eq, sub_zero] using ha.trans_lt (by linarith [hb m])


/-- Finite continuous approximation to the complete source Cesaro reward. -/
def chartIntervalCappedBias (k L H : ℕ) (z : RawState) : ℝ :=
  (∑ i ∈ Finset.range (L+1), intervalCappedReward (cappedBias k) H (L+i)
    (epochEmbed (oddChart z))) / (L+1 : ℕ)

def cesaroMissingMass (L H : ℕ) (z : RawState) : ℝ :=
  (∑ i ∈ Finset.range (L+1), powerMissingMass H (L+i) z) / (L+1 : ℕ)

private theorem average_abs_le (L : ℕ) (F : ℕ → ℝ) (B : ℝ)
    (hb : ∀ i ∈ Finset.range (L+1), |F i| ≤ B) :
    |(∑ i ∈ Finset.range (L+1), F i) / (L+1 : ℕ)| ≤ B := by
  have hn : (0 : ℝ) < (L+1 : ℕ) := by positivity
  rw [abs_div, abs_of_pos hn]
  apply (div_le_iff₀ hn).mpr
  calc
    _ ≤ ∑ i ∈ Finset.range (L+1), |F i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i ∈ Finset.range (L+1), B := Finset.sum_le_sum hb
    _ = B * (L+1 : ℕ) := by simp [mul_comm]

theorem chartFullBias_measurable (k L : ℕ) : Measurable (chartFullBias k L) := by
  have hm : Measurable (epochEmbed ∘ oddChart) := continuous_epochEmbed.measurable.comp
    (measurable_fst.prodMk ((measurable_const.mul measurable_snd).add measurable_const))
  exact (Finset.measurable_sum _ (fun i _ =>
    (fullEpochReward_measurable (cappedBias k) (cappedBias_precision k).continuous.measurable (L+i)).comp hm)).div_const _

theorem chartFullBias_abs_le (k L : ℕ) (z : RawState) :
    |chartFullBias k L z| ≤ (k : ℝ) + 1 := by
  apply average_abs_le
  intro i _
  exact fullEpochReward_abs_le _ (cappedBias_precision k).continuous.measurable
    _ (by positivity) (cappedBias_abs_le k) (L+i) _

private theorem chartIntervalCappedBias_continuous (k L H : ℕ) :
    Continuous (chartIntervalCappedBias k L H) :=
  (continuous_finsetSum _ (fun i _ =>
    (intervalCappedReward_continuous (cappedBias k) (cappedBias_precision k).continuous H (L+i)).comp
      (continuous_epochEmbed.comp (continuous_fst.prodMk
        ((continuous_const.mul continuous_snd).add continuous_const))))).div_const _

private theorem chartIntervalCappedBias_abs_le (k L H : ℕ) (z : RawState) :
    |chartIntervalCappedBias k L H z| ≤ (k : ℝ) + 1 := by
  apply average_abs_le
  intro i _
  exact intervalCappedReward_abs_le _ _ (by positivity) (cappedBias_abs_le k) H (L+i) _

private theorem cesaroMissingMass_continuous (L H : ℕ) : Continuous (cesaroMissingMass L H) :=
  (continuous_finsetSum _ (fun i _ => powerMissingMass_continuous H (L+i))).div_const _

private theorem cesaroMissingMass_nonneg (L H : ℕ) (z : RawState) :
    0 ≤ cesaroMissingMass L H z := by
  unfold cesaroMissingMass
  apply div_nonneg
  · exact Finset.sum_nonneg (fun i _ => powerMissingMass_nonneg H (L+i) z)
  · positivity

private theorem cesaroMissingMass_le_one (L H : ℕ) (z : RawState) :
    cesaroMissingMass L H z ≤ 1 := by
  unfold cesaroMissingMass
  apply (div_le_iff₀ (by positivity : (0 : ℝ) < (L+1 : ℕ))).mpr
  calc
    _ ≤ ∑ _i ∈ Finset.range (L+1), (1 : ℝ) :=
      Finset.sum_le_sum (fun i _ => powerMissingMass_le_one H (L+i) z)
    _ = _ := by simp

private theorem chartFullBias_finite_error (k L H : ℕ) (z : RawState) :
    |chartFullBias k L z - chartIntervalCappedBias k L H z| ≤
      ((k : ℝ)+1) * cesaroMissingMass L H z := by
  have he (i : ℕ) : |fullEpochReward (cappedBias k) (L+i) (epochEmbed (oddChart z)) -
      intervalCappedReward (cappedBias k) H (L+i) (epochEmbed (oddChart z))| ≤
      ((k : ℝ)+1) * powerMissingMass H (L+i) z := by
    rw [intervalCappedReward_integral _ (cappedBias_precision k).continuous _ (by positivity)
      (cappedBias_abs_le k)]
    exact fullEpochReward_finite_error _ (cappedBias_precision k).continuous.measurable
      _ (by positivity) (cappedBias_abs_le k) H (L+i) _
  have hn : (0 : ℝ) < (L+1 : ℕ) := by positivity
  unfold chartFullBias fullCesaroBias chartIntervalCappedBias cesaroMissingMass
  rw [← sub_div, ← Finset.sum_sub_distrib, abs_div, abs_of_pos hn, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hn.le
  calc
    _ ≤ ∑ i ∈ Finset.range (L+1), |fullEpochReward (cappedBias k) (L+i)
        (epochEmbed (oddChart z)) - intervalCappedReward (cappedBias k) H (L+i)
          (epochEmbed (oddChart z))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.range (L+1), ((k : ℝ)+1) * powerMissingMass H (L+i) z :=
      Finset.sum_le_sum (fun i _ => he i)
    _ = _ := by rw [Finset.mul_sum]

private theorem cesaroMissingMass_mean_limit (L : ℕ) :
    Tendsto (fun H => ∫ z, cesaroMissingMass L H z ∂rawHaar) atTop (𝓝 0) := by
  have ht := (tendsto_finsetSum (Finset.range (L+1))
    (fun i _ => powerMissingMass_mean_limit (L+i))).div_const (L+1 : ℕ)
  have heq (H : ℕ) : (∫ z, cesaroMissingMass L H z ∂rawHaar) =
      (∑ i ∈ Finset.range (L+1), ∫ z, powerMissingMass H (L+i) z ∂rawHaar) / (L+1 : ℕ) := by
    simp only [cesaroMissingMass]
    rw [integral_div, integral_finsetSum _ (fun i _ =>
      (powerMissingMass_continuous H (L+i)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _))]
  simpa only [heq, Finset.sum_const_zero, zero_div] using ht

/-- Full TYP for actual expected-count occupation, with each cap and lag
fixed before `m`, followed by removal of the return truncation. No FC,
stationarity, or TYP supplier is assumed. `D` is the original signed offset. -/
theorem actual_full_clock_typicality (D : ℤ) (k L : ℕ) :
    Tendsto (fun m => ∫ z,
      |chartFullBias k L z| -
        (∫ y : Z2, |chartFullBias k L (z.1,y)| ∂Collatz.ShortcutPair.haar)
      ∂chartOccupation D m) atTop (𝓝 0) :=
  centered_transport_of_missing_mass D (chartFullBias k L)
    (chartFullBias_measurable k L) (chartIntervalCappedBias k L) (cesaroMissingMass L)
    ((k : ℝ)+1) (by positivity) (chartFullBias_abs_le k L)
    (chartIntervalCappedBias_continuous k L) (chartIntervalCappedBias_abs_le k L)
    (cesaroMissingMass_continuous L) (cesaroMissingMass_nonneg L) (cesaroMissingMass_le_one L)
    (chartFullBias_finite_error k L) (cesaroMissingMass_mean_limit L)

end
end Collatz.N04FullTypicalityTransport
