import Collatz.N04StationaryGraphNull
import Mathlib.Probability.Kernel.Disintegration.StandardBorel
import Mathlib.Probability.Kernel.MeasurableLIntegral

/-!
# Conditional atomlessness without measurable atom enumeration

The set of conditional atoms of mass at least `1/(M+1)` is measurable and
has at most `M+1` points in each fiber. The concrete bounded-fiber nullity
theorem therefore removes every conditional atom directly.
-/

namespace Collatz.N04ConditionalAtoms

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology BigOperators
open Collatz.ShortcutPair Collatz.N04RawCompact
open Collatz.N04AffineCurveStationary Collatz.N04StationaryGraphNull

local instance : MeasurableSpace Z2 := borel Z2
local instance : BorelSpace Z2 := ⟨rfl⟩

/-- Joint singleton evaluation of a Markov kernel is measurable. -/
theorem measurable_kernel_singleton (κ : Kernel Z2 Z2) [IsMarkovKernel κ] :
    Measurable (fun z : RawState => κ z.1 {z.2}) := by
  let η : Kernel RawState Z2 := κ.comap Prod.fst measurable_fst
  have hm : MeasurableSet {x : RawState × Z2 | x.2 = x.1.2} :=
    measurableSet_eq_fun measurable_snd measurable_fst.snd
  have h := Kernel.measurable_kernel_prodMk_left (κ := η) hm
  change Measurable (fun z : RawState => κ z.1 {z.2})
  convert h using 1
  · ext x
    simp [η, Kernel.comap_apply]

/-- A fixed positive-mass threshold defines a bounded-fiber target. -/
def atomThreshold (κ : Kernel Z2 Z2) (M : ℕ) : Set RawState :=
  {z | ((M + 1 : ℕ) : ℝ≥0∞)⁻¹ ≤ κ z.1 {z.2}}

theorem measurableSet_atomThreshold (κ : Kernel Z2 Z2) [IsMarkovKernel κ] (M : ℕ) :
    MeasurableSet (atomThreshold κ M) :=
  measurableSet_le measurable_const (measurable_kernel_singleton κ)

theorem boundedFibers_atomThreshold (κ : Kernel Z2 Z2) [IsMarkovKernel κ] (M : ℕ) :
    BoundedFibers (M + 1) (atomThreshold κ M) := by
  intro s t ht
  have hsum : (t.card : ℝ≥0∞) / (M + 1 : ℕ) ≤ 1 := by
    calc
      (t.card : ℝ≥0∞) / (M + 1 : ℕ) =
          ∑ _d ∈ t, ((M + 1 : ℕ) : ℝ≥0∞)⁻¹ := by
        simp [div_eq_mul_inv]
      _ ≤ ∑ d ∈ t, κ s {d} := Finset.sum_le_sum fun d hd => ht d hd
      _ = κ s (t : Set Z2) := sum_measure_singleton
      _ ≤ 1 := (measure_mono (Set.subset_univ _)).trans_eq (measure_univ : κ s Set.univ = 1)
  have hr := ENNReal.toReal_mono (by simp : (1 : ℝ≥0∞) ≠ ∞) hsum
  have hreal : (t.card : ℝ) / (M + 1 : ℕ) ≤ 1 := by
    simpa only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_one] using hr
  have hcard : (t.card : ℝ) ≤ (M + 1 : ℕ) := by
    have hpos : (0 : ℝ) < (M + 1 : ℕ) := by positivity
    simpa only [one_mul] using (div_le_iff₀ hpos).mp hreal
  exact_mod_cast hcard

/-- The singleton mass vanishes at almost every point of the actual joint law. -/
theorem ae_conditional_singleton_zero (μ : Measure RawState) [IsProbabilityMeasure μ]
    [NullSingletonClass (Measure.map (Prod.fst : RawState → Z2) μ)]
    (hμ : RawStationary μ) :
    ∀ᵐ z ∂μ, μ.condKernel z.1 {z.2} = 0 := by
  have hthreshold : ∀ᵐ z ∂μ, ∀ M : ℕ, z ∉ atomThreshold μ.condKernel M := by
    apply ae_all_iff.mpr
    intro M
    exact ae_iff.mpr (by
      simpa only [not_not, Set.ofPred_mem_eq] using
        stationary_bounded_fibers_null μ hμ (M + 1) (atomThreshold μ.condKernel M)
          (measurableSet_atomThreshold μ.condKernel M)
          (boundedFibers_atomThreshold μ.condKernel M))
  have hlim : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
    ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
  filter_upwards [hthreshold] with z hz
  apply le_antisymm _ bot_le
  exact ge_of_tendsto hlim (Filter.Eventually.of_forall (fun n =>
    le_of_lt (not_le.mp (hz n))))

/-- If singleton mass is zero at almost every sampled point, every singleton
has zero mass. This statement requires no measurable enumeration of atoms. -/
theorem nullSingletonClass_of_ae (ν : Measure Z2)
    (hν : ∀ᵐ d ∂ν, ν {d} = 0) : NullSingletonClass ν := by
  constructor
  intro d
  by_contra hd
  have hsub : {d} ⊆ {x | ¬ν {x} = 0} := by
    intro x hx
    rw [Set.mem_singleton_iff.mp hx]
    exact hd
  exact hd (measure_mono_null hsub (ae_iff.mp hν))

/-- U5 for the actual disintegration of every raw stationary probability with
atomless level projection. No conditional atomlessness is assumed. -/
theorem ae_condKernel_nullSingletonClass (μ : Measure RawState) [IsProbabilityMeasure μ]
    [NullSingletonClass (Measure.map (Prod.fst : RawState → Z2) μ)]
    (hμ : RawStationary μ) :
    ∀ᵐ s ∂μ.fst, NullSingletonClass (μ.condKernel s) := by
  have h := ae_conditional_singleton_zero μ hμ
  have hjoint : ∀ᵐ z ∂(μ.fst ⊗ₘ μ.condKernel), μ.condKernel z.1 {z.2} = 0 := by
    have hnull : μ {z : RawState | μ.condKernel z.1 {z.2} ≠ 0} = 0 := ae_iff.mp h
    have hdis : μ.fst ⊗ₘ μ.condKernel = μ := μ.disintegrate μ.condKernel
    apply ae_iff.mpr
    rw [hdis]
    exact hnull
  have hc := Measure.ae_ae_of_ae_compProd hjoint
  filter_upwards [hc] with s hs
  exact nullSingletonClass_of_ae _ hs

end
end Collatz.N04ConditionalAtoms
