import Collatz.N04ConditionalCollision
import Collatz.N04MeasurePairing
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.ContinuousMap.Compact

/-!
# Actual level-density truncations for N04

The bounded-density laws are restrictions of the original stationary law.
Their conditional offset kernels are unchanged. The original law alone is
used for stationarity; truncation is fixed through the time limit.
-/

namespace Collatz.N04DensityTruncation

noncomputable section
attribute [local instance] Classical.propDecidable

open Set MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal BigOperators
open Collatz.ShortcutPair Collatz.N04RawCompact Collatz.N04ConditionalCollision

local instance : MeasurableSpace Z2 := borel Z2
local instance : BorelSpace Z2 := ⟨rfl⟩

local instance haar_nullSingletonClass : NullSingletonClass haar where
  measure_singleton s := by
    have hbound (n : ℕ) : haar {s} ≤ (n : ℝ≥0∞)⁻¹ := by
      have hsub : {s} ⊆ cylinder n (dyadicResidue n s) := by
        intro x hx
        rw [Set.mem_singleton_iff.mp hx]
        rfl
      have hn : n ≤ 2 ^ n := Nat.lt_two_pow_self.le
      have hn' : (n : ℝ≥0∞) ≤ (2 : ℝ≥0∞) ^ n := by exact_mod_cast hn
      exact (measure_mono hsub).trans
        ((haar_cylinder n _).le.trans (ENNReal.inv_le_inv.mpr hn'))
    exact le_antisymm
      (ge_of_tendsto ENNReal.tendsto_inv_nat_nhds_zero
        (Filter.Eventually.of_forall hbound)) bot_le

/-- Restricting only the level leaves the actual conditional kernel unchanged. -/
theorem compProd_restrict_level (σ : Measure Z2) [IsFiniteMeasure σ]
    (κ : Kernel Z2 Z2) [IsMarkovKernel κ] (A : Set Z2) (hA : MeasurableSet A) :
    (σ.restrict A) ⊗ₘ κ = (σ ⊗ₘ κ).restrict (Prod.fst ⁻¹' A) := by
  ext B hB
  rw [Measure.compProd_apply hB,
    Measure.restrict_apply hB,
    Measure.compProd_apply (hB.inter (hA.preimage measurable_fst))]
  rw [← lintegral_indicator hA]
  apply lintegral_congr
  intro s
  by_cases hs : s ∈ A
  · simp [hs, Set.preimage, Set.mem_inter_iff]
  · simp [hs, Set.preimage, Set.mem_inter_iff]

/-- Canonical Radon–Nikodym density cutoff, including the harmless `K = 0` case. -/
def densityCutoff (σ : Measure Z2) (K : ℕ) : Set Z2 :=
  {s | σ.rnDeriv haar s ≤ (K : ℝ≥0∞)}

theorem measurableSet_densityCutoff (σ : Measure Z2) (K : ℕ) :
    MeasurableSet (densityCutoff σ K) :=
  measurableSet_le (Measure.measurable_rnDeriv σ haar) measurable_const

/-- The literal restricted level law has density bounded by the cutoff. -/
theorem restrict_densityCutoff_le (σ : Measure Z2) [IsFiniteMeasure σ]
    (hσ : σ ≪ haar) (K : ℕ) :
    σ.restrict (densityCutoff σ K) ≤ (K : ℝ≥0∞) • haar := by
  have hA := measurableSet_densityCutoff σ K
  calc
    σ.restrict (densityCutoff σ K) =
        haar.withDensity ((densityCutoff σ K).indicator (σ.rnDeriv haar)) := by
      rw [withDensity_indicator hA, ← restrict_withDensity hA,
        Measure.withDensity_rnDeriv_eq σ haar hσ]
    _ ≤ haar.withDensity (fun _ => (K : ℝ≥0∞)) := by
      apply withDensity_mono
      apply Filter.Eventually.of_forall
      intro s
      by_cases hs : s ∈ densityCutoff σ K
      · simpa only [Set.indicator_of_mem hs] using
          (show σ.rnDeriv haar s ≤ (K : ℝ≥0∞) from hs)
      · simp only [Set.indicator_of_notMem hs]
        exact bot_le
    _ = (K : ℝ≥0∞) • haar := withDensity_const _

/-- The actual omitted level mass tends to zero under Haar absolute continuity. -/
theorem densityCutoff_tail_tendsto_zero (σ : Measure Z2) [IsFiniteMeasure σ]
    (hσ : σ ≪ haar) :
    Tendsto (fun K : ℕ => σ (densityCutoff σ K)ᶜ) atTop (𝓝 0) := by
  have hfinite : ∀ᵐ s ∂σ, σ.rnDeriv haar s ≠ ∞ :=
    hσ.ae_le (Measure.rnDeriv_ne_top σ haar)
  have hpoint : ∀ᵐ s ∂σ, Tendsto
      (fun K : ℕ => ((densityCutoff σ K)ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) s)
      atTop (𝓝 0) := by
    filter_upwards [hfinite] with s hs
    obtain ⟨N, hN⟩ := ENNReal.exists_nat_gt hs
    apply (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ≥0∞)) atTop (𝓝 0)).congr'
    apply Filter.eventually_atTop.mpr
    refine ⟨N, fun K hK => ?_⟩
    have hmem : s ∈ densityCutoff σ K :=
      hN.le.trans (by exact_mod_cast hK)
    simp [hmem]
  have hlim := tendsto_lintegral_of_dominated_convergence (μ := σ)
    (fun _ => (1 : ℝ≥0∞))
    (fun K => measurable_const.indicator (measurableSet_densityCutoff σ K).compl)
    (fun K => Filter.Eventually.of_forall (fun s => by
      by_cases hs : s ∈ (densityCutoff σ K)ᶜ <;> simp [hs]))
    (by rw [lintegral_one]; exact measure_ne_top σ Set.univ) hpoint
  have hmass (K : ℕ) :
      (∫⁻ s, ((densityCutoff σ K)ᶜ).indicator (fun _ => (1 : ℝ≥0∞)) s ∂σ) =
        σ (densityCutoff σ K)ᶜ := by
    rw [lintegral_indicator_const (measurableSet_densityCutoff σ K).compl, one_mul]
  simpa only [hmass, lintegral_zero] using hlim

/-- The finite actual joint restriction, with unchanged Markov conditionals. -/
def truncatedLaw (μ : Measure RawState) (K : ℕ) : Measure RawState :=
  μ.restrict (Prod.fst ⁻¹' densityCutoff μ.fst K)

instance truncatedLaw_isFiniteMeasure (μ : Measure RawState) [IsFiniteMeasure μ] (K : ℕ) :
    IsFiniteMeasure (truncatedLaw μ K) := by
  unfold truncatedLaw
  infer_instance

theorem truncatedLaw_eq_compProd (μ : Measure RawState) [IsProbabilityMeasure μ] (K : ℕ) :
    truncatedLaw μ K = (μ.fst.restrict (densityCutoff μ.fst K)) ⊗ₘ μ.condKernel := by
  rw [compProd_restrict_level _ _ _ (measurableSet_densityCutoff μ.fst K)]
  rw [μ.disintegrate μ.condKernel]
  rfl

/-- ENNReal and real finite-grid collisions use exactly the same cell masses. -/
theorem measureCriticalCollision_eq_toReal (α : Measure RawState) [IsFiniteMeasure α]
    (q : ℕ) :
    measureCriticalCollision α q = (jointCriticalCollision q α).toReal := by
  rw [measureCriticalCollision_eq_grid_sum, toReal_jointCriticalCollision]
  congr 1
  apply Finset.sum_congr rfl
  intro a _
  rw [measureReal_def,
    Measure.map_apply (continuous_jointResidue q).measurable (measurableSet_singleton a)]
  rfl

/-- Collision decay for every fixed, actual density truncation. -/
theorem truncatedLaw_collision_tendsto_zero
    (μ : Measure RawState) [IsProbabilityMeasure μ]
    (hμ : Collatz.N04AffineCurveStationary.RawStationary μ)
    (hlevel : μ.fst ≪ haar) (K : ℕ) :
    Tendsto (measureCriticalCollision (truncatedLaw μ K)) atTop (𝓝 0) := by
  let : NullSingletonClass (Measure.map (Prod.fst : RawState → Z2) μ) := by
    constructor
    intro s
    exact hlevel (measure_singleton s)
  have hatom := Collatz.N04ConditionalAtoms.ae_condKernel_nullSingletonClass μ hμ
  have hcollision := real_jointCriticalCollision_tendsto_zero_of_bounded_density
    (μ.fst.restrict (densityCutoff μ.fst K)) μ.condKernel
    (K : ℝ≥0∞) (by simp) (restrict_densityCutoff_le μ.fst hlevel K)
    (ae_restrict_of_ae hatom)
  rw [← truncatedLaw_eq_compProd μ K] at hcollision
  simpa only [← measureCriticalCollision_eq_toReal] using hcollision

/-- The actual fixed-truncation integrals vanish before removing the cutoff. -/
theorem truncatedLaw_character_integral_tendsto_zero
    (μ : Measure RawState) [IsProbabilityMeasure μ]
    (hμ : Collatz.N04AffineCurveStationary.RawStationary μ)
    (hlevel : μ.fst ≪ haar) (K L k frequency : ℕ)
    (c : ZMod (2 ^ L) → ℂ) (hfrequency : Odd frequency) :
    Tendsto (fun n : ℕ => ∫ z,
      (rawComplexOperator^[n]) (cylinderCharacter L k frequency c) z
      ∂truncatedLaw μ K) atTop (𝓝 0) := by
  let : IsFiniteMeasure (truncatedLaw μ K) := by
    unfold truncatedLaw
    infer_instance
  exact raw_character_integral_tendsto_zero _ L k frequency c hfrequency
    (hasCriticalCollisionDecay_of_tendsto _
      (truncatedLaw_collision_tendsto_zero μ hμ hlevel K) _)

/-- Supnorm contraction of the literal fair average, pointwise on every raw state. -/
theorem rawComplexOperator_norm_le {f : RawState → ℂ} {B : ℝ}
    (hf : ∀ z, ‖f z‖ ≤ B) (z : RawState) : ‖rawComplexOperator f z‖ ≤ B := by
  unfold rawComplexOperator
  rw [norm_div]
  norm_num only [Complex.norm_ofNat]
  have h := norm_add_le (f (raw0 z)) (f (raw1 z))
  have h0 := hf (raw0 z)
  have h1 := hf (raw1 z)
  linarith

theorem rawComplexOperator_iterate_norm_le {f : RawState → ℂ} {B : ℝ}
    (hf : ∀ z, ‖f z‖ ≤ B) (n : ℕ) (z : RawState) :
    ‖(rawComplexOperator^[n]) f z‖ ≤ B := by
  induction n generalizing z with
  | zero => exact hf z
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    exact rawComplexOperator_norm_le (fun z => ih z) z

/-- Exact integral difference is bounded by the actual omitted level mass. -/
theorem integral_sub_truncatedLaw_norm_le
    (μ : Measure RawState) [IsProbabilityMeasure μ] (K : ℕ)
    (f : RawState → ℂ) (hf : Continuous f) (B : ℝ)
    (hB : ∀ z, ‖f z‖ ≤ B) :
    ‖(∫ z, f z ∂μ) - ∫ z, f z ∂truncatedLaw μ K‖ ≤
      B * (μ.fst (densityCutoff μ.fst K)ᶜ).toReal := by
  let A : Set RawState := Prod.fst ⁻¹' densityCutoff μ.fst K
  have hA : MeasurableSet A :=
    (measurableSet_densityCutoff μ.fst K).preimage measurable_fst
  have hi : Integrable f μ :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change ‖(∫ z, f z ∂μ) - ∫ z in A, f z ∂μ‖ ≤ _
  rw [← setIntegral_compl hA hi]
  have hbound := norm_integral_le_of_norm_le_const (μ := μ.restrict Aᶜ)
    (Filter.Eventually.of_forall hB)
  have hmass : (μ.restrict Aᶜ).real Set.univ =
      (μ.fst (densityCutoff μ.fst K)ᶜ).toReal := by
    rw [measureReal_def, Measure.restrict_apply_univ]
    change (μ Aᶜ).toReal =
      ((Measure.map (Prod.fst : RawState → Z2) μ) (densityCutoff μ.fst K)ᶜ).toReal
    rw [Measure.map_apply measurable_fst (measurableSet_densityCutoff μ.fst K).compl]
    rfl
  simpa only [hmass] using hbound

/-- Actual stationary Haar-AC laws annihilate every primitive offset character.
No collision-decay, supplied mean, or stationary truncation hypothesis remains. -/
theorem stationary_character_mean_eq_zero
    (μ : Measure RawState) [IsProbabilityMeasure μ]
    (hμ : Collatz.N04AffineCurveStationary.RawStationary μ)
    (hlevel : μ.fst ≪ haar) (L k frequency : ℕ)
    (c : ZMod (2 ^ L) → ℂ) (hfrequency : Odd frequency) :
    ∫ z, cylinderCharacter L k frequency c z ∂μ = 0 := by
  let f := cylinderCharacter L k frequency c
  let B := ‖cylinderCharacterMap L k frequency c‖
  have hB : ∀ z, ‖f z‖ ≤ B :=
    fun z => (cylinderCharacterMap L k frequency c).norm_coe_le_norm z
  apply Collatz.N04CriticalCollision.mean_eq_zero_of_vanishing_truncations
    (z := fun K n => ∫ z, (rawComplexOperator^[n]) f z ∂truncatedLaw μ K)
    (ε := fun K => (μ.fst (densityCutoff μ.fst K)ᶜ).toReal) (B := B)
  · intro K
    exact truncatedLaw_character_integral_tendsto_zero μ hμ hlevel K L k frequency c hfrequency
  · have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp
      (densityCutoff_tail_tendsto_zero μ.fst hlevel)
    simpa only [ENNReal.toReal_zero, Function.comp_def] using h
  · intro K n
    rw [← raw_character_stationary_mean μ hμ L k frequency n c]
    exact integral_sub_truncatedLaw_norm_le μ K _
      (raw_character_iterate_jointPrecision L k frequency n c).continuous B
      (rawComplexOperator_iterate_norm_le hB n)

end
end Collatz.N04DensityTruncation
